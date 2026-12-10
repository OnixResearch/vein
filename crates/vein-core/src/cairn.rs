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

use crate::cluster::{SeamCategory, SeamCluster, StructuralTypeCluster};
use crate::index::{AnalysisReport, ExactMatchKind};
use crate::normalize::{TypeDeclKind, UnitKind};
use crate::unit_graph::{
    ResolvedExternalDep, SharedLibBundle, UnitGraph, UnitId, UnitPlacementRecommendation,
};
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
        .filter(|(_, c)| c.members.iter().any(|m| m.role.is_first_party()))
        .map(|(roi, c)| seam_proposal(roi, c, workspace));
    let type_proposals = types
        .into_iter()
        .filter(|(_, c)| c.members.iter().any(|m| m.role.is_first_party()))
        .map(|(roi, c)| type_proposal(roi, c, workspace));
    seam_proposals
        .chain(type_proposals)
        .take(max_proposals)
        .collect()
}

/// Emit deterministic Cairn proposals for unit-graph [`SharedLibBundle`]s, ranked by ROI
/// descending (ties by duplicated lines desc, then bundle id asc).
///
/// Editable `repos`, `files`, and `[parallel] Replace` tasks strictly include first-party
/// consumer sites and never ask to modify read-only dependencies. Verification tasks are
/// ordered topologically using `unit_graph` (target/new library first, then consumer units
/// in dependency order).
pub fn emit_unit_graph_cairn_proposals(
    report: &AnalysisReport,
    unit_graph: &UnitGraph,
    bundles: &[SharedLibBundle],
    max_proposals: usize,
) -> Vec<CairnProposal> {
    let clusters_by_id: BTreeMap<&str, &SeamCluster> =
        report.clusters.iter().map(|c| (c.id.as_str(), c)).collect();
    let types_by_hash: BTreeMap<&str, &StructuralTypeCluster> = report
        .structural_type_clusters
        .iter()
        .map(|t| (t.shape_blake3.as_str(), t))
        .collect();

    let mut ranked: Vec<(u64, &SharedLibBundle)> = bundles
        .iter()
        .map(|b| (scale_roi(b.total_roi_score), b))
        .collect();
    ranked.sort_by(|(ra, a), (rb, b)| {
        rb.cmp(ra)
            .then_with(|| b.total_duplicated_lines.cmp(&a.total_duplicated_lines))
            .then_with(|| a.id.cmp(&b.id))
    });

    ranked
        .into_iter()
        .take(max_proposals)
        .map(|(roi, bundle)| {
            bundle_proposal(roi, bundle, unit_graph, &clusters_by_id, &types_by_hash)
        })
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

/// One read-only dependency symbol documented in a dependency-reuse proposal.
struct DepRef {
    package: String,
    symbol: String,
    file: String,
    lines: String,
}

/// Kind-specific inputs to [`render_dep_reuse_proposal`].
struct DepReuseSpec<'a> {
    slug: String,
    roi: u64,
    symbol: &'a str,
    hash: &'a str,
    what: String,
    detail: String,
    editable_sites: Vec<Site>,
    dep_refs: Vec<DepRef>,
}

fn render_dep_reuse_proposal(spec: DepReuseSpec<'_>, editable_repos: Vec<String>) -> CairnProposal {
    let files = sorted_distinct(spec.editable_sites.iter().map(|s| s.file.as_str()));
    let primary = spec.dep_refs.first();
    let target_symbol = primary.map_or_else(
        || spec.symbol.to_owned(),
        |d| format!("{}::{}", d.package, d.symbol),
    );
    let target_pkg = primary.map_or("dependency", |d| d.package.as_str());
    let target_rec = format!("reuse read-only dependency `{target_symbol}`");
    let title = format!(
        "Reuse `{target_symbol}` instead of duplicated `{}` ({} editable site(s) across {} repo(s))",
        spec.symbol,
        spec.editable_sites.len(),
        editable_repos.len()
    );
    let roi = format!("{}.{:03}", spec.roi / 1000, spec.roi % 1000);

    let mut proposal = String::new();
    let _ = writeln!(proposal, "## Why\n");
    let _ = writeln!(
        proposal,
        "`vein` found {} matching read-only dependency `{target_symbol}` in {} (seam `{}`, ROI score {roi}). {}\n",
        spec.what,
        backticked(&editable_repos),
        spec.hash,
        spec.detail
    );
    let _ = writeln!(proposal, "Reusable read-only dependency symbol(s):");
    for dep in &spec.dep_refs {
        let _ = writeln!(
            proposal,
            "- `{}::{}` in `{}` ({}) [read-only]",
            dep.package, dep.symbol, dep.file, dep.lines
        );
    }
    let _ = writeln!(proposal, "\n## What Changes\n");
    let _ = writeln!(
        proposal,
        "- Reuse `{target_symbol}` from read-only dependency `{target_pkg}` (do not modify dependency sources)."
    );
    let _ = writeln!(
        proposal,
        "- Replace each editable first-party duplicate below with a use of `{target_symbol}`:"
    );
    for site in &spec.editable_sites {
        let _ = writeln!(
            proposal,
            "  - `{}` in `{}` ({})",
            site.symbol, site.file, site.lines
        );
    }
    let _ = writeln!(proposal, "\n## Impact\n");
    let _ = writeln!(proposal, "- **Repos**: {}", backticked(&editable_repos));
    let _ = writeln!(proposal, "- **Files**: {}", backticked(&files));
    let _ = writeln!(proposal, "- **Shared crate**: {target_rec}");

    let mut tasks = String::new();
    let _ = writeln!(tasks, "## Phase 1: Dependency Reuse\n");
    let _ = writeln!(
        tasks,
        "- [ ] [serial] Ensure `{target_pkg}` is declared in `[dependencies]` for every affected first-party crate."
    );
    for site in &spec.editable_sites {
        let _ = writeln!(
            tasks,
            "- [ ] [parallel] Replace `{}` in `{}` ({}) with `{target_symbol}`.",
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
        repos: editable_repos,
        files,
        target_recommendation: Some(target_rec),
        proposal_markdown: proposal,
        tasks_markdown: tasks,
    }
}

fn seam_proposal(roi: u64, c: &SeamCluster, workspace: Option<&WorkspaceGraph>) -> CairnProposal {
    let editable: Vec<_> = c
        .members
        .iter()
        .filter(|m| m.role.is_first_party())
        .collect();
    let dep_members: Vec<_> = c
        .members
        .iter()
        .filter(|m| m.role.is_dependency())
        .collect();
    let symbol = editable
        .first()
        .copied()
        .or_else(|| c.members.first())
        .map_or("seam", |m| m.symbol.as_str());
    let what = format!(
        "{} {} units ({})",
        c.member_count,
        unit_kind_label(c.kind),
        exact_kind_label(c.exact_kind)
    );
    let detail = format!(
        "They span {} crate(s) and duplicate ~{} lines (average {} lines each, min Jaccard {:.3}).",
        c.crate_count, c.duplicated_lines, c.avg_lines, c.min_jaccard
    );

    if c.category == SeamCategory::DependencyReuse || !dep_members.is_empty() {
        let editable_sites = editable
            .iter()
            .map(|m| Site {
                file: format!("{}/{}", m.repo, m.path),
                symbol: m.symbol.clone(),
                lines: format!("L{}-L{}", m.start_line, m.end_line),
            })
            .collect();
        let dep_refs = dep_members
            .iter()
            .map(|m| DepRef {
                package: m
                    .package_name
                    .clone()
                    .unwrap_or_else(|| dep_package_label(&m.repo)),
                symbol: m.symbol.clone(),
                file: format!("{}/{}", m.repo, m.path),
                lines: format!("L{}-L{}", m.start_line, m.end_line),
            })
            .collect();
        return render_dep_reuse_proposal(
            DepReuseSpec {
                slug: build_slug(symbol, &c.id),
                roi,
                symbol,
                hash: &c.id,
                what,
                detail,
                editable_sites,
                dep_refs,
            },
            sorted_distinct(editable.iter().map(|m| m.repo.as_str())),
        );
    }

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
        what,
        detail,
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
    let editable: Vec<_> = c
        .members
        .iter()
        .filter(|m| m.role.is_first_party())
        .collect();
    let dep_members: Vec<_> = c
        .members
        .iter()
        .filter(|m| m.role.is_dependency())
        .collect();
    let symbol = editable
        .first()
        .copied()
        .or_else(|| c.members.first())
        .map_or("type", |m| m.name.as_str());
    let what = format!(
        "{} structurally identical {} declarations",
        c.member_count,
        type_kind_label(c.kind)
    );
    let detail = format!("Shared shape: `{}`.", c.canonical_signature);

    if !dep_members.is_empty() {
        let editable_sites = editable
            .iter()
            .map(|m| Site {
                file: format!("{}/{}", m.repo, m.path),
                symbol: m.name.clone(),
                lines: format!("L{}", m.line),
            })
            .collect();
        let dep_refs = dep_members
            .iter()
            .map(|m| DepRef {
                package: dep_package_label(&m.repo),
                symbol: m.name.clone(),
                file: format!("{}/{}", m.repo, m.path),
                lines: format!("L{}", m.line),
            })
            .collect();
        return render_dep_reuse_proposal(
            DepReuseSpec {
                slug: build_slug(symbol, &c.shape_blake3),
                roi,
                symbol,
                hash: &c.shape_blake3,
                what,
                detail,
                editable_sites,
                dep_refs,
            },
            sorted_distinct(editable.iter().map(|m| m.repo.as_str())),
        );
    }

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
        what,
        detail,
        sites,
        target,
    };
    render_proposal(
        spec,
        sorted_distinct(c.members.iter().map(|m| m.repo.as_str())),
    )
}

fn dep_package_label(repo: &str) -> String {
    if let Some(rest) = repo.strip_prefix("dep:cargo:") {
        let rest = rest.split('#').next().unwrap_or(rest);
        let pkg = rest.split('@').next().unwrap_or(rest);
        if !pkg.is_empty() {
            return pkg.to_owned();
        }
    } else if let Some(rest) = repo.strip_prefix("dep:nix:") {
        let pkg = rest.split('#').next().unwrap_or(rest);
        if !pkg.is_empty() {
            return pkg.to_owned();
        }
    }
    repo.to_owned()
}

/// Deterministic topological order of `units` according to `unit_graph` (dependencies before
/// dependents), breaking ties by [`UnitId`].
fn topological_unit_order(units: &[UnitId], unit_graph: &UnitGraph) -> Vec<UnitId> {
    let unique: BTreeSet<UnitId> = units.iter().cloned().collect();
    let mut in_degree: BTreeMap<UnitId, usize> =
        unique.iter().map(|id| (id.clone(), 0usize)).collect();
    let mut dependents: BTreeMap<UnitId, Vec<UnitId>> = BTreeMap::new();

    for unit in &unique {
        let trans = unit_graph.transitive_deps(unit);
        for dep in &unique {
            if dep != unit && trans.contains(dep) {
                *in_degree.entry(unit.clone()).or_insert(0) += 1;
                dependents
                    .entry(dep.clone())
                    .or_default()
                    .push(unit.clone());
            }
        }
    }

    let mut ready: BTreeSet<UnitId> = in_degree
        .iter()
        .filter(|(_, deg)| **deg == 0)
        .map(|(id, _)| id.clone())
        .collect();
    let mut ordered = Vec::with_capacity(unique.len());
    while let Some(next) = ready.pop_first() {
        ordered.push(next.clone());
        if let Some(children) = dependents.get(&next) {
            for child in children {
                if let Some(deg) = in_degree.get_mut(child) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert(child.clone());
                    }
                }
            }
        }
    }
    // Append any remaining nodes (e.g. if an external graph contained a cycle) deterministically.
    for id in unique {
        if !ordered.contains(&id) {
            ordered.push(id);
        }
    }
    ordered
}

fn render_cargo_deps_snippet(crate_name: &str, deps: &[ResolvedExternalDep]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "```toml");
    let _ = writeln!(out, "[package]");
    let _ = writeln!(out, "name = \"{crate_name}\"");
    let _ = writeln!(out, "version = \"0.1.0\"");
    let _ = writeln!(out, "edition = \"2021\"");
    let _ = writeln!(out, "\n[dependencies]");
    for dep in deps {
        let _ = writeln!(out, "{} = \"{}\"", dep.name, dep.version_req);
    }
    let _ = write!(out, "```");
    out
}

fn collect_bundle_editable_sites(
    bundle: &SharedLibBundle,
    clusters_by_id: &BTreeMap<&str, &SeamCluster>,
    types_by_hash: &BTreeMap<&str, &StructuralTypeCluster>,
) -> (Vec<Site>, BTreeSet<String>) {
    let mut site_set: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut repos: BTreeSet<String> = BTreeSet::new();

    for cid in &bundle.seam_cluster_ids {
        if let Some(cluster) = clusters_by_id.get(cid.as_str()) {
            for m in cluster.members.iter().filter(|m| m.role.is_first_party()) {
                repos.insert(m.repo.clone());
                site_set.insert((
                    format!("{}/{}", m.repo, m.path),
                    format!("L{}-L{}", m.start_line, m.end_line),
                    m.symbol.clone(),
                ));
            }
        }
    }
    for hash in &bundle.type_cluster_hashes {
        if let Some(tc) = types_by_hash.get(hash.as_str()) {
            for m in tc.members.iter().filter(|m| m.role.is_first_party()) {
                repos.insert(m.repo.clone());
                site_set.insert((
                    format!("{}/{}", m.repo, m.path),
                    format!("L{}", m.line),
                    m.name.clone(),
                ));
            }
        }
    }

    let sites = site_set
        .into_iter()
        .map(|(file, lines, symbol)| Site {
            file,
            symbol,
            lines,
        })
        .collect();
    (sites, repos)
}

fn bundle_proposal(
    roi: u64,
    bundle: &SharedLibBundle,
    unit_graph: &UnitGraph,
    clusters_by_id: &BTreeMap<&str, &SeamCluster>,
    types_by_hash: &BTreeMap<&str, &StructuralTypeCluster>,
) -> CairnProposal {
    let (editable_sites, mut repo_set) =
        collect_bundle_editable_sites(bundle, clusters_by_id, types_by_hash);
    let is_editable_unit = |id: &UnitId| {
        unit_graph
            .get(id)
            .map_or(!id.repo.starts_with("dep:"), |n| n.role.is_first_party())
    };
    let editable_consumers: Vec<UnitId> = bundle
        .consumers
        .iter()
        .filter(|id| is_editable_unit(id))
        .cloned()
        .collect();
    for c in &editable_consumers {
        repo_set.insert(c.repo.clone());
    }
    if let UnitPlacementRecommendation::ExtractToExistingUnit { target, .. } = &bundle.placement
        && is_editable_unit(target)
    {
        repo_set.insert(target.repo.clone());
    }

    let repos: Vec<String> = repo_set.into_iter().collect();
    let files = sorted_distinct(editable_sites.iter().map(|s| s.file.as_str()));
    let topo_consumers = topological_unit_order(&editable_consumers, unit_graph);
    let slug = build_slug(&bundle.suggested_name, &bundle.id);
    let roi_str = format!("{}.{:03}", roi / 1000, roi % 1000);
    let symbols_list = if bundle.symbols.is_empty() {
        "shared helpers".to_owned()
    } else {
        backticked(&bundle.symbols)
    };

    let mut proposal = String::new();
    let mut tasks = String::new();
    let (title, target_rec) = match &bundle.placement {
        UnitPlacementRecommendation::ReuseExistingDependency {
            dep,
            dep_version,
            already_direct_in,
            needs_dep_in,
        } => {
            let ver = dep_version
                .as_deref()
                .map(|v| format!(" (v{v})"))
                .unwrap_or_default();
            let target_rec = format!("reuse existing dependency `{}`{ver}", dep.unit);
            let title = format!(
                "Reuse `{}` across {} consumer unit(s) (bundle `{}`)",
                dep.unit,
                editable_consumers.len(),
                bundle.id
            );

            let _ = writeln!(proposal, "## Why\n");
            let _ = writeln!(
                proposal,
                "`vein` found ~{} duplicated lines across {} consumer unit(s) matching read-only dependency `{}`{ver} (bundle `{}`, ROI score {roi_str}).\n",
                bundle.total_duplicated_lines,
                editable_consumers.len(),
                dep.unit,
                bundle.id
            );
            let _ = writeln!(proposal, "## What Changes\n");
            let _ = writeln!(
                proposal,
                "- Reuse `{}`{ver} directly for symbols: {symbols_list} (do not modify dependency sources).",
                dep.unit
            );
            if !already_direct_in.is_empty() {
                let names: Vec<String> =
                    already_direct_in.iter().map(ToString::to_string).collect();
                let _ = writeln!(
                    proposal,
                    "- Already a direct dependency in: {}.",
                    backticked(&names)
                );
            }
            if !needs_dep_in.is_empty() {
                let names: Vec<String> = needs_dep_in.iter().map(ToString::to_string).collect();
                let _ = writeln!(
                    proposal,
                    "- Add `{}` to `[dependencies]` in: {}.",
                    dep.unit,
                    backticked(&names)
                );
            }
            if !editable_sites.is_empty() {
                let _ = writeln!(proposal, "- Replace editable first-party sites:");
                for site in &editable_sites {
                    let _ = writeln!(
                        proposal,
                        "  - `{}` in `{}` ({})",
                        site.symbol, site.file, site.lines
                    );
                }
            }

            let _ = writeln!(tasks, "## Phase 1: Dependency Reuse\n");
            for unit in needs_dep_in.iter().filter(|u| is_editable_unit(u)) {
                let _ = writeln!(
                    tasks,
                    "- [ ] [serial] Add `{}`{ver} to `[dependencies]` of `{unit}`.",
                    dep.unit
                );
            }
            for site in &editable_sites {
                let _ = writeln!(
                    tasks,
                    "- [ ] [parallel] Replace `{}` in `{}` ({}) with `{}`.",
                    site.symbol, site.file, site.lines, dep.unit
                );
            }
            let _ = writeln!(tasks, "\n## Phase 2: Verification\n");
            for unit in &topo_consumers {
                let _ = writeln!(
                    tasks,
                    "- [ ] [serial] Verify `{unit}` (`cargo test -p {} --all-targets` in `{}`).",
                    unit.unit, unit.repo
                );
            }
            let _ = writeln!(
                tasks,
                "- [ ] [serial] Re-run `vein` and confirm bundle `{}` seams are resolved.",
                bundle.id
            );
            (title, target_rec)
        }
        UnitPlacementRecommendation::ExtractToExistingUnit {
            target,
            units_needing_dep,
            external_deps_to_add,
        } => {
            let target_rec = format!("extract into existing unit `{target}`");
            let title = format!(
                "Extract {} symbol(s) into `{}` across {} unit(s)",
                bundle.symbols.len(),
                target.unit,
                editable_consumers.len()
            );

            let _ = writeln!(proposal, "## Why\n");
            let _ = writeln!(
                proposal,
                "`vein` grouped {} seam cluster(s) and {} structural type cluster(s) (~{} duplicated lines, ROI score {roi_str}, bundle `{}`) sharing consumers in {}.\n",
                bundle.seam_cluster_ids.len(),
                bundle.type_cluster_hashes.len(),
                bundle.total_duplicated_lines,
                bundle.id,
                backticked(&repos)
            );
            let _ = writeln!(proposal, "## What Changes\n");
            let _ = writeln!(
                proposal,
                "- Extract canonical shared symbols into `{target}`: {symbols_list}."
            );
            if !external_deps_to_add.is_empty() {
                let _ = writeln!(
                    proposal,
                    "- Add minimal external dependencies to `{target}`'s `Cargo.toml`:\n"
                );
                let _ = writeln!(proposal, "```toml");
                let _ = writeln!(proposal, "[dependencies]");
                for dep in external_deps_to_add {
                    let _ = writeln!(proposal, "{} = \"{}\"", dep.name, dep.version_req);
                }
                let _ = writeln!(proposal, "```\n");
            }
            if !units_needing_dep.is_empty() {
                let names: Vec<String> =
                    units_needing_dep.iter().map(ToString::to_string).collect();
                let _ = writeln!(
                    proposal,
                    "- Add a dependency on `{target}` from: {}.",
                    backticked(&names)
                );
            }
            if !editable_sites.is_empty() {
                let _ = writeln!(proposal, "- Replace editable consumer duplicates:");
                for site in &editable_sites {
                    let _ = writeln!(
                        proposal,
                        "  - `{}` in `{}` ({})",
                        site.symbol, site.file, site.lines
                    );
                }
            }

            let _ = writeln!(tasks, "## Phase 1: Extraction\n");
            if !external_deps_to_add.is_empty() {
                let dep_names: Vec<String> = external_deps_to_add
                    .iter()
                    .map(|d| format!("{} = \"{}\"", d.name, d.version_req))
                    .collect();
                let _ = writeln!(
                    tasks,
                    "- [ ] [serial] Add external dependencies ({}) to `{target}`.",
                    backticked(&dep_names)
                );
            }
            let _ = writeln!(
                tasks,
                "- [ ] [serial] Extract canonical symbols ({symbols_list}) into `{target}`."
            );
            for unit in units_needing_dep.iter().filter(|u| is_editable_unit(u)) {
                let _ = writeln!(
                    tasks,
                    "- [ ] [serial] Add dependency on `{target}` in `{unit}`."
                );
            }
            for site in &editable_sites {
                let _ = writeln!(
                    tasks,
                    "- [ ] [parallel] Replace `{}` in `{}` ({}) with `{target}`.",
                    site.symbol, site.file, site.lines
                );
            }
            let _ = writeln!(tasks, "\n## Phase 2: Verification\n");
            let _ = writeln!(
                tasks,
                "- [ ] [serial] Verify target `{target}` first (`cargo test -p {} --all-targets` in `{}`).",
                target.unit, target.repo
            );
            for unit in topo_consumers.iter().filter(|u| *u != target) {
                let _ = writeln!(
                    tasks,
                    "- [ ] [serial] Verify consumer `{unit}` (`cargo test -p {} --all-targets` in `{}`).",
                    unit.unit, unit.repo
                );
            }
            let _ = writeln!(
                tasks,
                "- [ ] [serial] Re-run `vein` and confirm bundle `{}` seams are resolved.",
                bundle.id
            );
            (title, target_rec)
        }
        UnitPlacementRecommendation::SynthesizeNewSharedLib {
            suggested_name,
            consumers,
            minimal_external_deps,
            reason,
        } => {
            let deps = if minimal_external_deps.is_empty() {
                &bundle.minimal_external_deps
            } else {
                minimal_external_deps
            };
            let target_rec = format!("create new shared library crate `{suggested_name}`");
            let title = format!(
                "Synthesize shared library `{suggested_name}` ({} symbol(s) across {} consumer(s))",
                bundle.symbols.len(),
                editable_consumers.len()
            );

            let _ = writeln!(proposal, "## Why\n");
            let _ = writeln!(
                proposal,
                "`vein` grouped {} seam cluster(s) and {} structural type cluster(s) (~{} duplicated lines, ROI score {roi_str}, bundle `{}`) across {}. {reason}.\n",
                bundle.seam_cluster_ids.len(),
                bundle.type_cluster_hashes.len(),
                bundle.total_duplicated_lines,
                bundle.id,
                backticked(&repos)
            );
            let _ = writeln!(proposal, "## What Changes\n");
            let _ = writeln!(
                proposal,
                "- Synthesize new shared library crate `{suggested_name}` exporting: {symbols_list}."
            );
            let _ = writeln!(proposal, "- Minimal `Cargo.toml` for `{suggested_name}`:\n");
            let _ = writeln!(
                proposal,
                "{}\n",
                render_cargo_deps_snippet(suggested_name, deps)
            );
            let consumer_labels: Vec<String> = consumers
                .iter()
                .filter(|c| is_editable_unit(c))
                .map(ToString::to_string)
                .collect();
            if !consumer_labels.is_empty() {
                let _ = writeln!(
                    proposal,
                    "- Wire `{suggested_name}` into consumers: {}.",
                    backticked(&consumer_labels)
                );
            }
            if !editable_sites.is_empty() {
                let _ = writeln!(proposal, "- Replace editable consumer duplicates:");
                for site in &editable_sites {
                    let _ = writeln!(
                        proposal,
                        "  - `{}` in `{}` ({})",
                        site.symbol, site.file, site.lines
                    );
                }
            }

            let _ = writeln!(tasks, "## Phase 1: Synthesize Shared Library\n");
            let _ = writeln!(
                tasks,
                "- [ ] [serial] Scaffold `crates/{suggested_name}/` with the minimal `Cargo.toml` and export {symbols_list}."
            );
            for unit in &topo_consumers {
                let _ = writeln!(
                    tasks,
                    "- [ ] [serial] Add `{suggested_name}` to `[dependencies]` of `{unit}`."
                );
            }
            for site in &editable_sites {
                let _ = writeln!(
                    tasks,
                    "- [ ] [parallel] Replace `{}` in `{}` ({}) with `{suggested_name}`.",
                    site.symbol, site.file, site.lines
                );
            }
            let _ = writeln!(tasks, "\n## Phase 2: Verification\n");
            let _ = writeln!(
                tasks,
                "- [ ] [serial] Verify new shared library `{suggested_name}` first (`cargo test -p {suggested_name} --all-targets`)."
            );
            for unit in &topo_consumers {
                let _ = writeln!(
                    tasks,
                    "- [ ] [serial] Verify consumer `{unit}` (`cargo test -p {} --all-targets` in `{}`).",
                    unit.unit, unit.repo
                );
            }
            let _ = writeln!(
                tasks,
                "- [ ] [serial] Re-run `vein` and confirm bundle `{}` seams are resolved.",
                bundle.id
            );
            (title, target_rec)
        }
    };

    let _ = writeln!(proposal, "\n## Impact\n");
    let _ = writeln!(proposal, "- **Repos**: {}", backticked(&repos));
    let _ = writeln!(proposal, "- **Files**: {}", backticked(&files));
    let _ = writeln!(proposal, "- **Shared crate**: {target_rec}");

    CairnProposal {
        slug,
        title,
        roi_score: roi,
        repos,
        files,
        target_recommendation: Some(target_rec),
        proposal_markdown: proposal,
        tasks_markdown: tasks,
    }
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

    #[test]
    fn dependency_reuse_proposals_exclude_read_only_dep_files_and_repos() {
        use crate::index::SourceRole;

        let fp_unit = unit("my-app", "src/hash.rs", "digest_bytes");
        let mut dep_unit = unit("dep:cargo:blake3@1.5.0", "src/lib.rs", "hash");
        dep_unit.role = SourceRole::DirectDependency;
        dep_unit.package_name = Some("blake3".to_owned());

        let mut dep_seam = seam("deadbeef00112233", 42.0, vec![fp_unit, dep_unit.clone()]);
        dep_seam.category = SeamCategory::DependencyReuse;

        // Dep-only seam should be skipped entirely.
        let mut dep_only_seam = seam("1111222233334444", 10.0, vec![dep_unit.clone(), dep_unit]);
        dep_only_seam.category = SeamCategory::Logic;

        let dep_type = StructuralTypeCluster {
            shape_blake3: "abcdef0123456789".to_owned(),
            kind: TypeDeclKind::Struct,
            canonical_signature: "struct { key: String }".to_owned(),
            member_count: 2,
            repo_count: 2,
            members: vec![
                TypeMemberRef {
                    repo: "my-app".to_owned(),
                    path: "src/types.rs".to_owned(),
                    name: "LocalKey".to_owned(),
                    line: 5,
                    serde_attrs: Vec::new(),
                    role: SourceRole::FirstParty,
                },
                TypeMemberRef {
                    repo: "dep:cargo:keylib@2.0.0".to_owned(),
                    path: "src/lib.rs".to_owned(),
                    name: "Key".to_owned(),
                    line: 12,
                    serde_attrs: Vec::new(),
                    role: SourceRole::DirectDependency,
                },
            ],
            language: None,
        };

        let r = report(vec![dep_seam, dep_only_seam], vec![dep_type]);
        let proposals = emit_cairn_proposals(&r, None, 10);
        assert_eq!(proposals.len(), 2);

        let seam_p = &proposals[0];
        assert_eq!(seam_p.repos, ["my-app"]);
        assert_eq!(seam_p.files, ["my-app/src/hash.rs"]);
        assert!(
            seam_p.proposal_markdown.contains("blake3::hash"),
            "{}",
            seam_p.proposal_markdown
        );
        assert!(
            seam_p
                .tasks_markdown
                .contains("- [ ] [parallel] Replace `digest_bytes` in `my-app/src/hash.rs`"),
            "{}",
            seam_p.tasks_markdown
        );
        assert!(
            !seam_p
                .tasks_markdown
                .contains("Replace `hash` in `dep:cargo:blake3"),
            "{}",
            seam_p.tasks_markdown
        );

        let type_p = &proposals[1];
        assert_eq!(type_p.repos, ["my-app"]);
        assert_eq!(type_p.files, ["my-app/src/types.rs"]);
        assert!(type_p.proposal_markdown.contains("keylib::Key"));
        assert!(!type_p.tasks_markdown.contains("Replace `Key`"));
    }

    #[test]
    fn emit_unit_graph_cairn_proposals_emits_cargo_snippet_and_topological_verification() {
        use crate::index::SourceRole;

        let meta = serde_json::json!({
            "workspace_root": "/ws/fleet",
            "workspace_members": ["app-id", "mid-id"],
            "packages": [
                {
                    "name": "app",
                    "version": "0.1.0",
                    "id": "app-id",
                    "source": null,
                    "manifest_path": "/ws/fleet/crates/app/Cargo.toml",
                    "dependencies": [{"name": "mid", "req": "*", "kind": null, "target": null}],
                    "targets": [{"kind": ["bin"]}]
                },
                {
                    "name": "mid",
                    "version": "0.1.0",
                    "id": "mid-id",
                    "source": null,
                    "manifest_path": "/ws/fleet/crates/mid/Cargo.toml",
                    "dependencies": [{"name": "serde", "req": "^1.0", "kind": null, "target": null}],
                    "targets": [{"kind": ["lib"]}]
                },
                {
                    "name": "serde",
                    "version": "1.0.200",
                    "id": "serde-id",
                    "source": "registry+https://github.com/rust-lang/crates.io-index",
                    "manifest_path": "/cargo/serde/Cargo.toml",
                    "dependencies": [],
                    "targets": [{"kind": ["lib"]}]
                }
            ],
            "resolve": {
                "nodes": [
                    {
                        "id": "app-id",
                        "deps": [{"name": "mid", "pkg": "mid-id", "dep_kinds": [{"kind": null, "target": null}]}],
                        "features": []
                    },
                    {
                        "id": "mid-id",
                        "deps": [{"name": "serde", "pkg": "serde-id", "dep_kinds": [{"kind": null, "target": null}]}],
                        "features": []
                    },
                    {
                        "id": "serde-id",
                        "deps": [],
                        "features": []
                    }
                ]
            }
        });
        let ug =
            UnitGraph::from_cargo_metadata_json(&[("fleet", &meta.to_string())], &BTreeMap::new())
                .unwrap();

        let app_id = UnitId {
            repo: "fleet".to_owned(),
            unit: "app".to_owned(),
        };
        let mid_id = UnitId {
            repo: "fleet".to_owned(),
            unit: "mid".to_owned(),
        };
        let serde_id = UnitId {
            repo: "dep:cargo:serde@1.0.200".to_owned(),
            unit: "serde".to_owned(),
        };

        let mut dep_member = unit("dep:cargo:serde@1.0.200", "src/lib.rs", "serialize");
        dep_member.role = SourceRole::DirectDependency;
        let s1 = seam(
            "aaaa1111bbbb2222",
            80.0,
            vec![
                unit("fleet", "crates/app/src/main.rs", "encode"),
                unit("fleet", "crates/mid/src/lib.rs", "encode"),
                dep_member,
            ],
        );
        let r = report(vec![s1], Vec::new());

        let bundles = vec![
            SharedLibBundle {
                id: "1111222233334444".to_owned(),
                suggested_name: "fleet-shared".to_owned(),
                placement: UnitPlacementRecommendation::SynthesizeNewSharedLib {
                    suggested_name: "fleet-shared".to_owned(),
                    consumers: vec![app_id.clone(), mid_id.clone()],
                    minimal_external_deps: vec![ResolvedExternalDep {
                        name: "serde".to_owned(),
                        version_req: "^1.0".to_owned(),
                    }],
                    reason: "shared serialization logic".to_owned(),
                },
                consumers: vec![app_id.clone(), mid_id.clone()],
                minimal_external_deps: vec![ResolvedExternalDep {
                    name: "serde".to_owned(),
                    version_req: "^1.0".to_owned(),
                }],
                seam_cluster_ids: vec!["aaaa1111bbbb2222".to_owned()],
                type_cluster_hashes: Vec::new(),
                symbols: vec!["encode".to_owned()],
                total_duplicated_lines: 40,
                total_roi_score: 80.0,
            },
            SharedLibBundle {
                id: "5555666677778888".to_owned(),
                suggested_name: "serde".to_owned(),
                placement: UnitPlacementRecommendation::ReuseExistingDependency {
                    dep: serde_id,
                    dep_version: Some("1.0.200".to_owned()),
                    already_direct_in: vec![mid_id.clone()],
                    needs_dep_in: vec![app_id.clone()],
                },
                consumers: vec![app_id.clone(), mid_id.clone()],
                minimal_external_deps: Vec::new(),
                seam_cluster_ids: vec!["aaaa1111bbbb2222".to_owned()],
                type_cluster_hashes: Vec::new(),
                symbols: vec!["encode".to_owned()],
                total_duplicated_lines: 20,
                total_roi_score: 50.0,
            },
            SharedLibBundle {
                id: "99990000aaaabbbb".to_owned(),
                suggested_name: "mid".to_owned(),
                placement: UnitPlacementRecommendation::ExtractToExistingUnit {
                    target: mid_id.clone(),
                    units_needing_dep: Vec::new(),
                    external_deps_to_add: vec![ResolvedExternalDep {
                        name: "blake3".to_owned(),
                        version_req: "1".to_owned(),
                    }],
                },
                consumers: vec![app_id, mid_id],
                minimal_external_deps: Vec::new(),
                seam_cluster_ids: vec!["aaaa1111bbbb2222".to_owned()],
                type_cluster_hashes: Vec::new(),
                symbols: vec!["encode".to_owned()],
                total_duplicated_lines: 15,
                total_roi_score: 30.0,
            },
        ];

        let proposals = emit_unit_graph_cairn_proposals(&r, &ug, &bundles, 10);
        assert_eq!(proposals.len(), 3);
        assert_eq!(proposals[0].roi_score, 80_000);
        assert_eq!(proposals[1].roi_score, 50_000);
        assert_eq!(proposals[2].roi_score, 30_000);

        // SynthesizeNewSharedLib checks:
        let synth = &proposals[0];
        assert_valid_slug(&synth.slug);
        assert_eq!(synth.repos, ["fleet"]);
        assert_eq!(
            synth.files,
            [
                "fleet/crates/app/src/main.rs",
                "fleet/crates/mid/src/lib.rs"
            ]
        );
        assert!(synth.proposal_markdown.contains("```toml"));
        assert!(synth.proposal_markdown.contains("serde = \"^1.0\""));
        assert!(synth.proposal_markdown.contains("`encode`"));
        assert!(!synth.tasks_markdown.contains("dep:cargo:serde"));
        // Topological verification: fleet-shared -> mid -> app (since app depends on mid).
        let idx_new = synth
            .tasks_markdown
            .find("Verify new shared library `fleet-shared`")
            .unwrap();
        let idx_mid = synth
            .tasks_markdown
            .find("Verify consumer `fleet/mid`")
            .unwrap();
        let idx_app = synth
            .tasks_markdown
            .find("Verify consumer `fleet/app`")
            .unwrap();
        assert!(
            idx_new < idx_mid && idx_mid < idx_app,
            "{}",
            synth.tasks_markdown
        );

        // ReuseExistingDependency checks:
        let reuse = &proposals[1];
        assert_eq!(reuse.repos, ["fleet"]);
        assert!(reuse.proposal_markdown.contains("1.0.200"));
        assert!(reuse.tasks_markdown.contains("Add `serde`"));
        assert!(!reuse.tasks_markdown.contains("dep:cargo:serde"));

        // ExtractToExistingUnit checks:
        let extract = &proposals[2];
        assert!(extract.proposal_markdown.contains("blake3 = \"1\""));
        let idx_tgt = extract
            .tasks_markdown
            .find("Verify target `fleet/mid` first")
            .unwrap();
        let idx_cons = extract
            .tasks_markdown
            .find("Verify consumer `fleet/app`")
            .unwrap();
        assert!(idx_tgt < idx_cons, "{}", extract.tasks_markdown);
    }
}
