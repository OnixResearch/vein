//! Cairn change proposals (`.cairn/changes/<slug>/{proposal,tasks}.md`) for the
//! highest-ROI seams of an [`AnalysisReport`].
//!
//! Seam clusters rank first (by scaled ROI desc, then cluster id asc); remaining budget
//! goes to structural type clusters, scored as
//! `1000 * (member_count - 1) * (1 + 0.35 * (repo_count - 1))` and ranked the same way
//! (ties by `shape_blake3`). When a [`WorkspaceGraph`] is supplied, members spanning
//! several crates of one repository get a shared-crate target recommendation.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::cluster::{SeamCluster, StructuralTypeCluster};
use crate::index::AnalysisReport;
use crate::index::ExactMatchKind;
use crate::normalize::{TypeDeclKind, UnitKind};
use crate::workspace::{SharedCrateRecommendation, WorkspaceGraph};

const SLUG_PREFIX: &str = "vein-extract";
const SLUG_MAX_LEN: usize = 64;
const HASH_PREFIX_LEN: usize = 8;

/// A ready-to-claim Cairn change package for one seam.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CairnProposal {
    /// `.cairn/changes/<slug>/` directory name: `[a-z0-9-]`, at most 64 chars.
    pub slug: String,
    pub title: String,
    /// ROI score scaled by 1000 and rounded, for exact deterministic ordering.
    pub roi_score: u64,
    /// Sorted, distinct repositories holding members.
    pub repos: Vec<String>,
    /// Sorted, distinct `<repo>/<path>` member files.
    pub files: Vec<String>,
    pub target_recommendation: Option<String>,
    pub proposal_markdown: String,
    pub tasks_markdown: String,
}

/// Rank seams and emit up to `max_proposals` Cairn proposals (see module docs).
pub fn emit_cairn_proposals(
    report: &AnalysisReport,
    workspace: Option<&WorkspaceGraph>,
    max_proposals: usize,
) -> Vec<CairnProposal> {
    let mut seams: Vec<(u64, &SeamCluster)> = report
        .clusters
        .iter()
        .map(|c| (scale_roi(c.roi_score), c))
        .collect();
    seams.sort_by(|(ra, a), (rb, b)| rb.cmp(ra).then_with(|| a.id.cmp(&b.id)));

    let mut types: Vec<(u64, &StructuralTypeCluster)> = report
        .structural_type_clusters
        .iter()
        .map(|c| (type_roi(c), c))
        .collect();
    types.sort_by(|(ra, a), (rb, b)| rb.cmp(ra).then_with(|| a.shape_blake3.cmp(&b.shape_blake3)));

    let seam_proposals = seams
        .into_iter()
        .map(|(roi, c)| seam_proposal(roi, c, workspace));
    let type_proposals = types
        .into_iter()
        .filter(|(_, c)| !c.members.is_empty())
        .map(|(roi, c)| type_proposal(roi, c, workspace));
    seam_proposals
        .chain(type_proposals)
        .take(max_proposals)
        .collect()
}

/// `round(roi * 1000)`; negative and NaN scores saturate to 0.
fn scale_roi(roi: f64) -> u64 {
    (roi * 1000.0).round() as u64
}

fn type_roi(c: &StructuralTypeCluster) -> u64 {
    let spread_bonus = 1.0 + 0.35 * c.repo_count.saturating_sub(1) as f64;
    scale_roi(c.member_count.saturating_sub(1) as f64 * spread_bonus)
}

/// Lowercase kebab-case: camelCase boundaries and every non-alphanumeric run become a
/// single `-`; no leading or trailing dash.
fn kebab(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut prev_lower_or_digit = false;
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            if ch.is_ascii_uppercase() && prev_lower_or_digit && !out.ends_with('-') {
                out.push('-');
            }
            prev_lower_or_digit = ch.is_ascii_lowercase() || ch.is_ascii_digit();
            out.push(ch.to_ascii_lowercase());
        } else {
            prev_lower_or_digit = false;
            if !out.is_empty() && !out.ends_with('-') {
                out.push('-');
            }
        }
    }
    while out.ends_with('-') {
        out.pop();
    }
    out
}

/// `vein-extract-<symbol>-<hash8>`, with the symbol truncated so the slug fits 64 chars.
fn build_slug(symbol: &str, hash: &str) -> String {
    let hash: String = kebab(hash)
        .replace('-', "")
        .chars()
        .take(HASH_PREFIX_LEN)
        .collect();
    let fixed = SLUG_PREFIX.len() + 1 + hash.len() + usize::from(!hash.is_empty());
    let mut symbol: String = kebab(symbol)
        .chars()
        .take(SLUG_MAX_LEN.saturating_sub(fixed))
        .collect();
    while symbol.ends_with('-') {
        symbol.pop();
    }
    [SLUG_PREFIX, symbol.as_str(), hash.as_str()]
        .into_iter()
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join("-")
}

fn root_display(root: &str) -> &str {
    if root.is_empty() { "<repo root>" } else { root }
}

fn backticked(names: &[String]) -> String {
    names
        .iter()
        .map(|n| format!("`{n}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn render_recommendation(rec: &SharedCrateRecommendation) -> (String, String) {
    match rec {
        SharedCrateRecommendation::ExistingCommonDependency {
            target_crate,
            target_root,
        } => (
            target_crate.clone(),
            format!(
                "extract into existing shared dependency `{target_crate}` (`{}`)",
                root_display(target_root)
            ),
        ),
        SharedCrateRecommendation::SafeDependencyAddition {
            target_crate,
            target_root,
            crates_needing_dep,
        } => {
            let mut text = format!(
                "extract into `{target_crate}` (`{}`)",
                root_display(target_root)
            );
            if !crates_needing_dep.is_empty() {
                let _ = write!(
                    text,
                    " and add a dependency on it from {}",
                    backticked(crates_needing_dep)
                );
            }
            (target_crate.clone(), text)
        }
        SharedCrateRecommendation::NewSharedCrateNeeded {
            suggested_name,
            reason,
        } => (
            suggested_name.clone(),
            format!("create a new shared crate `{suggested_name}`: {reason}"),
        ),
    }
}

/// Shared-crate recommendations for members that span several crates of one repository,
/// as `<repo>: <text>` lines joined by `; `. Each repo pairs its first owning crate (by
/// name) with every other owning crate; duplicate recommendations are dropped.
fn recommend_target<'a>(
    workspace: Option<&WorkspaceGraph>,
    sites: impl Iterator<Item = (&'a str, &'a str)>,
) -> Option<String> {
    let workspace = workspace?;
    // repo -> crate name -> first member path owned by that crate.
    let mut by_repo: BTreeMap<&str, BTreeMap<&str, &str>> = BTreeMap::new();
    for (repo, path) in sites {
        if let Some(krate) = workspace.crate_for_file(repo, path) {
            let crates = by_repo.entry(repo).or_default();
            let first = crates.entry(krate.name.as_str()).or_insert(path);
            if path < *first {
                *first = path;
            }
        }
    }
    let mut lines: Vec<String> = Vec::new();
    for (repo, crates) in &by_repo {
        let mut paths = crates.values();
        let Some(anchor) = paths.next() else {
            continue;
        };
        for other in paths {
            if let Some(rec) = workspace.recommend_shared_crate(repo, anchor, other) {
                let line = format!("{repo}: {}", render_recommendation(&rec).1);
                if !lines.contains(&line) {
                    lines.push(line);
                }
            }
        }
    }
    (!lines.is_empty()).then(|| lines.join("; "))
}

fn exact_kind_label(kind: ExactMatchKind) -> &'static str {
    match kind {
        ExactMatchKind::ExactNormalizedAst => "exact normalized-AST clones",
        ExactMatchKind::LiteralParameterized => "literal-parameterized clones",
        ExactMatchKind::NearClone => "near clones",
    }
}

fn unit_kind_label(kind: UnitKind) -> &'static str {
    crate::vein_shared::unit_kind_label(kind)
}

fn type_kind_label(kind: TypeDeclKind) -> &'static str {
    crate::vein_shared::type_kind_label(kind)
}

/// One duplicate site rendered into the markdown.
struct Site {
    file: String,
    symbol: String,
    lines: String,
}

/// Kind-specific inputs to [`render_proposal`].
struct ProposalSpec<'a> {
    slug: String,
    roi: u64,
    symbol: &'a str,
    hash: &'a str,
    /// e.g. `3 function units (exact normalized-AST clones)`.
    what: String,
    /// Extra `## Why` sentence.
    detail: String,
    sites: Vec<Site>,
    target: Option<String>,
}

fn sorted_distinct<'a>(items: impl Iterator<Item = &'a str>) -> Vec<String> {
    items
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(str::to_owned)
        .collect()
}

fn render_proposal(spec: ProposalSpec<'_>, repos: Vec<String>) -> CairnProposal {
    let files = sorted_distinct(spec.sites.iter().map(|s| s.file.as_str()));
    let title = format!(
        "Extract duplicated `{}` ({} copies across {} repo(s))",
        spec.symbol,
        spec.sites.len(),
        repos.len()
    );
    let roi = format!("{}.{:03}", spec.roi / 1000, spec.roi % 1000);
    let destination = spec.target.as_ref().map_or_else(
        || "a shared location both call sites can depend on".to_owned(),
        |t| format!("the recommended shared crate ({t})"),
    );

    let mut proposal = String::new();
    let _ = writeln!(proposal, "## Why\n");
    let _ = writeln!(
        proposal,
        "`vein` found {} in {} (seam `{}`, ROI score {roi}). {}\n",
        spec.what,
        backticked(&repos),
        spec.hash,
        spec.detail
    );
    let _ = writeln!(proposal, "## What Changes\n");
    let _ = writeln!(
        proposal,
        "- Extract one canonical `{}` into {destination}.",
        spec.symbol
    );
    let _ = writeln!(
        proposal,
        "- Replace each duplicate below with a use of the canonical definition:"
    );
    for site in &spec.sites {
        let _ = writeln!(
            proposal,
            "  - `{}` in `{}` ({})",
            site.symbol, site.file, site.lines
        );
    }
    let _ = writeln!(proposal, "\n## Impact\n");
    let _ = writeln!(proposal, "- **Repos**: {}", backticked(&repos));
    let _ = writeln!(proposal, "- **Files**: {}", backticked(&files));
    match &spec.target {
        Some(target) => {
            let _ = writeln!(proposal, "- **Shared crate**: {target}");
        }
        None => {
            let _ = writeln!(
                proposal,
                "- **Shared crate**: no cross-crate recommendation; choose the extraction target \
                 during design."
            );
        }
    }

    let mut tasks = String::new();
    let _ = writeln!(tasks, "## Phase 1: Extraction\n");
    let _ = writeln!(
        tasks,
        "- [ ] [serial] Create the canonical `{}` in {destination}.",
        spec.symbol
    );
    for site in &spec.sites {
        let _ = writeln!(
            tasks,
            "- [ ] [parallel] Replace `{}` in `{}` ({}) with the canonical definition.",
            site.symbol, site.file, site.lines
        );
    }
    let _ = writeln!(tasks, "\n## Phase 2: Verification\n");
    let _ = writeln!(
        tasks,
        "- [ ] [serial] Re-run `vein` and confirm seam `{}` is no longer reported.",
        spec.hash
    );
    let _ = writeln!(
        tasks,
        "- [ ] [serial] Run `cargo test --all-targets` and `cargo clippy --all-targets -- -D warnings` \
         in every touched repository."
    );

    CairnProposal {
        slug: spec.slug,
        title,
        roi_score: spec.roi,
        repos,
        files,
        target_recommendation: spec.target,
        proposal_markdown: proposal,
        tasks_markdown: tasks,
    }
}

fn seam_proposal(roi: u64, c: &SeamCluster, workspace: Option<&WorkspaceGraph>) -> CairnProposal {
    let symbol = c.members.first().map_or("seam", |m| m.symbol.as_str());
    let sites = c
        .members
        .iter()
        .map(|m| Site {
            file: format!("{}/{}", m.repo, m.path),
            symbol: m.symbol.clone(),
            lines: format!("L{}-L{}", m.start_line, m.end_line),
        })
        .collect();
    let target = recommend_target(
        workspace,
        c.members.iter().map(|m| (m.repo.as_str(), m.path.as_str())),
    );
    let spec = ProposalSpec {
        slug: build_slug(symbol, &c.id),
        roi,
        symbol,
        hash: &c.id,
        what: format!(
            "{} {} units ({})",
            c.member_count,
            unit_kind_label(c.kind),
            exact_kind_label(c.exact_kind)
        ),
        detail: format!(
            "They span {} crate(s) and duplicate ~{} lines (average {} lines each, min Jaccard {:.3}).",
            c.crate_count, c.duplicated_lines, c.avg_lines, c.min_jaccard
        ),
        sites,
        target,
    };
    render_proposal(
        spec,
        sorted_distinct(c.members.iter().map(|m| m.repo.as_str())),
    )
}

fn type_proposal(
    roi: u64,
    c: &StructuralTypeCluster,
    workspace: Option<&WorkspaceGraph>,
) -> CairnProposal {
    let symbol = c.members.first().map_or("type", |m| m.name.as_str());
    let sites = c
        .members
        .iter()
        .map(|m| Site {
            file: format!("{}/{}", m.repo, m.path),
            symbol: m.name.clone(),
            lines: format!("L{}", m.line),
        })
        .collect();
    let target = recommend_target(
        workspace,
        c.members.iter().map(|m| (m.repo.as_str(), m.path.as_str())),
    );
    let spec = ProposalSpec {
        slug: build_slug(symbol, &c.shape_blake3),
        roi,
        symbol,
        hash: &c.shape_blake3,
        what: format!(
            "{} structurally identical {} declarations",
            c.member_count,
            type_kind_label(c.kind)
        ),
        detail: format!("Shared shape: `{}`.", c.canonical_signature),
        sites,
        target,
    };
    render_proposal(
        spec,
        sorted_distinct(c.members.iter().map(|m| m.repo.as_str())),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cluster::TypeMemberRef;
    use crate::index::CodeUnitRef;

    fn unit(repo: &str, path: &str, symbol: &str) -> CodeUnitRef {
        CodeUnitRef {
            repo: repo.to_owned(),
            path: path.to_owned(),
            kind: UnitKind::Function,
            symbol: symbol.to_owned(),
            start_line: 4,
            end_line: 20,
            line_count: 17,
            token_count: 90,
            blake3: "0".repeat(64),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: Default::default(),
            visibility: Default::default(),
            package_name: None,
        }
    }

    fn seam(id: &str, roi: f64, members: Vec<CodeUnitRef>) -> SeamCluster {
        SeamCluster {
            id: id.to_owned(),
            kind: UnitKind::Function,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
            member_count: members.len(),
            repo_count: members
                .iter()
                .map(|m| m.repo.as_str())
                .collect::<BTreeSet<_>>()
                .len(),
            crate_count: 2,
            avg_lines: 17,
            duplicated_lines: 17,
            min_jaccard: 1.0,
            avg_jaccard: 1.0,
            roi_score: roi,
            members,
            category: Default::default(),
        }
    }

    fn type_cluster(hash: &str, names: &[&str]) -> StructuralTypeCluster {
        StructuralTypeCluster {
            shape_blake3: hash.to_owned(),
            kind: TypeDeclKind::Struct,
            canonical_signature: "struct { id: String }".to_owned(),
            member_count: names.len(),
            repo_count: names.len(),
            members: names
                .iter()
                .enumerate()
                .map(|(i, n)| TypeMemberRef {
                    repo: format!("repo-{i}"),
                    path: "src/types.rs".to_owned(),
                    name: (*n).to_owned(),
                    line: 3,
                    serde_attrs: Vec::new(),
                    role: Default::default(),
                })
                .collect(),
            language: None,
        }
    }

    fn report(clusters: Vec<SeamCluster>, types: Vec<StructuralTypeCluster>) -> AnalysisReport {
        AnalysisReport {
            schema_version: 2,
            files_indexed: 0,
            files_skipped_parse_error: 0,
            units_indexed: 0,
            matches: Vec::new(),
            repeated_types: Vec::new(),
            clusters,
            structural_type_clusters: types,
        }
    }

    fn assert_valid_slug(slug: &str) {
        assert!(slug.len() <= SLUG_MAX_LEN, "{slug} too long");
        assert!(
            slug.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-'),
            "{slug}"
        );
        assert!(
            !slug.starts_with('-') && !slug.ends_with('-') && !slug.contains("--"),
            "{slug}"
        );
        assert!(slug.starts_with("vein-extract-"), "{slug}");
    }

    #[test]
    fn slugs_are_clean_kebab_case() {
        assert_eq!(
            build_slug("Config::parseHTTPHeader", "ABCDEF0123456789"),
            "vein-extract-config-parse-httpheader-abcdef01"
        );
        assert_eq!(build_slug("__run__", "00ff"), "vein-extract-run-00ff");
        assert_eq!(build_slug("::", "deadbeefcafe"), "vein-extract-deadbeef");
        let long = build_slug(&"very_long_symbol_name_".repeat(10), "0123456789abcdef");
        assert_valid_slug(&long);
        assert!(long.ends_with("-01234567"), "{long}");
        for sym in ["a--b", "-x-", "Ünïcode_fn", "fn#block0", "x_-_y"] {
            assert_valid_slug(&build_slug(sym, "1234abcd"));
        }
    }

    #[test]
    fn ranks_by_roi_then_hash_and_respects_budget() {
        let r = report(
            vec![
                seam(
                    "bbbbbbbbbbbbbbbb",
                    10.0,
                    vec![unit("a", "src/x.rs", "low"), unit("b", "src/x.rs", "low")],
                ),
                seam(
                    "cccccccccccccccc",
                    50.0,
                    vec![unit("a", "src/y.rs", "high"), unit("b", "src/y.rs", "high")],
                ),
                seam(
                    "aaaaaaaaaaaaaaaa",
                    10.0,
                    vec![unit("a", "src/z.rs", "tie"), unit("b", "src/z.rs", "tie")],
                ),
            ],
            vec![type_cluster("ffffffffffffffff", &["WireJob", "WireJob2"])],
        );
        let all = emit_cairn_proposals(&r, None, 10);
        let slugs: Vec<&str> = all.iter().map(|p| p.slug.as_str()).collect();
        assert_eq!(
            slugs,
            [
                "vein-extract-high-cccccccc",
                "vein-extract-tie-aaaaaaaa",
                "vein-extract-low-bbbbbbbb",
                "vein-extract-wire-job-ffffffff",
            ]
        );
        assert_eq!(all[0].roi_score, 50_000);
        assert_eq!(all[3].roi_score, 1_350);
        for p in &all {
            assert_valid_slug(&p.slug);
            assert_eq!(p.target_recommendation, None);
        }
        assert_eq!(all[0].repos, ["a", "b"]);
        assert_eq!(all[0].files, ["a/src/y.rs", "b/src/y.rs"]);
        assert!(all[0].proposal_markdown.starts_with("## Why\n"));
        assert!(all[0].proposal_markdown.contains("## What Changes"));
        assert!(
            all[0]
                .tasks_markdown
                .contains("- [ ] [parallel] Replace `high` in `b/src/y.rs` (L4-L20)")
        );

        assert_eq!(emit_cairn_proposals(&r, None, 2).len(), 2);
        assert!(emit_cairn_proposals(&r, None, 0).is_empty());
        assert_eq!(emit_cairn_proposals(&r, None, 10), all, "deterministic");
    }

    #[test]
    fn workspace_graph_supplies_shared_crate_target() {
        let manifests: BTreeMap<(String, String), String> = [
            ("crates/app-core/Cargo.toml", "[package]\nname = \"app-core\"\n"),
            (
                "crates/app-cli/Cargo.toml",
                "[package]\nname = \"app-cli\"\n[dependencies]\napp-core = { path = \"../app-core\" }\n",
            ),
            (
                "crates/app-web/Cargo.toml",
                "[package]\nname = \"app-web\"\n[dependencies]\napp-core = { path = \"../app-core\" }\n",
            ),
        ]
        .into_iter()
        .map(|(path, text)| (("mono".to_owned(), path.to_owned()), text.to_owned()))
        .collect();
        let graph = WorkspaceGraph::from_manifests(&manifests);
        let r = report(
            vec![seam(
                "0123456789abcdef",
                30.0,
                vec![
                    unit("mono", "crates/app-cli/src/util.rs", "render_table"),
                    unit("mono", "crates/app-web/src/view.rs", "render_table"),
                ],
            )],
            Vec::new(),
        );

        let with = emit_cairn_proposals(&r, Some(&graph), 5);
        let target = with[0].target_recommendation.as_deref().unwrap();
        assert!(target.starts_with("mono: "), "{target}");
        assert!(target.contains("`app-core`"), "{target}");
        assert!(with[0].proposal_markdown.contains("app-core"));
        assert!(with[0].tasks_markdown.contains("app-core"));

        let without = emit_cairn_proposals(&r, None, 5);
        assert_eq!(without[0].target_recommendation, None);
        assert!(!without[0].proposal_markdown.contains("app-core"));
    }
}
