//! Seam-lint entry points for direct import by `OnixResearch/octet`.
//!
//! Two pure, zero-I/O functions turn `(repo, path, source)` triples into flat
//! lint diagnostics:
//!
//! * [`check_sources_for_seams`] analyzes a whole corpus and flags both sides of every
//!   reported clone and every member of every structural type cluster.
//! * [`check_candidate_against_corpus`] checks one candidate file (an edited file or a
//!   snippet about to be written) against an existing corpus and returns only
//!   diagnostics anchored in the candidate. It powers incremental lints and
//!   search-before-write.
//!
//! Every output is a pure function of the configuration and the *set* of inputs.
//! Corpus order never changes the result.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::Analyzer;
use crate::cluster::canonical_unit_order;
use crate::index::{
    AnalysisConfig, AnalysisReport, BlockDetectionPolicy, CloneMatch, CodeUnitRef, CrossRepoPolicy,
    ExactMatchKind, TestPolicy, classify_exact,
};
use crate::intern::compute_shingles_tokens;
use crate::normalize::{FileExtraction, TypeDeclKind, UnitKind};
use crate::types::TypeShape;

/// Rule for units whose normalized ASTs are identical, literals included.
pub const RULE_EXACT_CLONE: &str = "vein/exact-clone";
/// Rule for units identical up to literal values.
pub const RULE_LITERAL_CLONE: &str = "vein/literal-clone";
/// Rule for units above the configured Jaccard/containment thresholds.
pub const RULE_NEAR_CLONE: &str = "vein/near-clone";
/// Rule for `struct`/`enum`/`trait` declarations with identical structural shapes.
pub const RULE_TYPE_SHAPE_CLONE: &str = "vein/type-shape-clone";

/// Lint severity of a seam diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SeamSeverity {
    Error,
    Warning,
    Note,
}

/// One lint finding: a unit (or type) at `path` duplicating a counterpart.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct OctetSeamDiagnostic {
    /// One of the `RULE_*` constants.
    pub rule_id: String,
    pub severity: SeamSeverity,
    pub repo: String,
    pub path: String,
    pub start_line: usize,
    pub end_line: usize,
    pub symbol: String,
    pub counterpart_repo: String,
    pub counterpart_path: String,
    pub counterpart_symbol: String,
    pub counterpart_start_line: usize,
    /// Shingle Jaccard similarity; `1.0` for type-shape clones.
    pub jaccard: f64,
    pub message: String,
}

/// Analysis thresholds plus per-rule severities.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct OctetSeamCheckConfig {
    pub analysis: AnalysisConfig,
    pub exact_severity: SeamSeverity,
    pub literal_severity: SeamSeverity,
    pub near_severity: SeamSeverity,
    pub type_shape_severity: SeamSeverity,
    pub include_type_shapes: bool,
}

impl Default for OctetSeamCheckConfig {
    fn default() -> Self {
        Self {
            analysis: AnalysisConfig::default(),
            exact_severity: SeamSeverity::Warning,
            literal_severity: SeamSeverity::Warning,
            near_severity: SeamSeverity::Note,
            type_shape_severity: SeamSeverity::Note,
            include_type_shapes: true,
        }
    }
}

impl OctetSeamCheckConfig {
    fn severity_for(&self, kind: ExactMatchKind) -> SeamSeverity {
        match kind {
            ExactMatchKind::ExactNormalizedAst => self.exact_severity,
            ExactMatchKind::LiteralParameterized => self.literal_severity,
            ExactMatchKind::NearClone => self.near_severity,
        }
    }
}

/// Whether `snippet` parses as a Rust file containing at least one top-level `fn` item
/// with a `self` receiver (which must be wrapped in an `impl` block to extract as a
/// [`UnitKind::Method`]).
///
/// Uses `syn::parse_file` directly so doc comments, string literals, generic `Fn(...)`
/// bounds, and arbitrary `self` receiver types are handled by the real Rust grammar.
pub fn snippet_has_top_level_receiver_fn(snippet: &str) -> bool {
    let Ok(file) = syn::parse_file(snippet) else {
        return false;
    };
    file.items
        .iter()
        .any(|item| matches!(item, syn::Item::Fn(f) if f.sig.receiver().is_some()))
}

/// Analyze every `(repo, path, source)` triple and flag both sides of every reported
/// clone match, plus (when `include_type_shapes`) every member of every structural
/// type cluster. Sources that fail to parse are skipped.
pub fn check_sources_for_seams(
    sources: &[(String, String, String)],
    config: &OctetSeamCheckConfig,
) -> Vec<OctetSeamDiagnostic> {
    let mut analyzer = Analyzer::new(config.analysis.clone());
    for (repo, path, source) in sources {
        analyzer.ingest_source(repo, path, source);
    }
    diagnostics_from_report(&analyzer.finish(), config)
}

/// Convert an existing [`AnalysisReport`] into diagnostics, as
/// [`check_sources_for_seams`] does: two per clone match (one anchored at each side),
/// in match order, then one per structural type cluster member.
pub fn diagnostics_from_report(
    report: &AnalysisReport,
    config: &OctetSeamCheckConfig,
) -> Vec<OctetSeamDiagnostic> {
    let mut out = Vec::with_capacity(report.matches.len() * 2);
    for m in &report.matches {
        out.push(code_diagnostic(
            &m.left,
            &m.right,
            m.exact_ast_match,
            m.jaccard,
            config,
        ));
        out.push(code_diagnostic(
            &m.right,
            &m.left,
            m.exact_ast_match,
            m.jaccard,
            config,
        ));
    }
    if config.include_type_shapes {
        for cluster in &report.structural_type_clusters {
            let sites: Vec<TypeSite<'_>> = cluster
                .members
                .iter()
                .map(|m| TypeSite {
                    repo: &m.repo,
                    path: &m.path,
                    name: &m.name,
                    line: m.line,
                    kind: cluster.kind,
                })
                .collect();
            for (i, site) in sites.iter().enumerate() {
                let counterpart = if i == 0 { sites.get(1) } else { sites.first() };
                if let Some(counterpart) = counterpart {
                    out.push(type_diagnostic(
                        site,
                        counterpart,
                        &cluster.canonical_signature,
                        config,
                    ));
                }
            }
        }
    }
    out
}

/// Check whether `candidate_source`, to live at `(candidate_repo, candidate_path)`,
/// duplicates code already in `corpus` (or duplicates itself).
///
/// Every returned diagnostic is anchored in the candidate file. Unlike a full
/// analysis, the candidate is compared against every corpus unit directly, so a match
/// is never hidden by exact-group collapsing or by corpus-wide `max_matches`
/// truncation. Semantics:
///
/// * A corpus entry at `(candidate_repo, candidate_path)` is the previous version of
///   the candidate and is ignored. Duplicate corpus keys keep the entry with the
///   lexicographically smallest source.
/// * Units obey `test_policy`, `min_shared_shingles`, `min_jaccard`/`min_containment`
///   (exact and literal clones always pass), `cross_repo` (same-file pairs need
///   [`CrossRepoPolicy::IncludeSameRepo`]), and `block_detection`.
/// * Code diagnostics sort by Jaccard, containment, and clone strength (all
///   descending), then site, and are capped at `max_matches`. Type-shape diagnostics
///   follow, sorted by site, under a separate `max_matches` cap.
/// * An unparsable candidate yields no diagnostics; unparsable corpus files are skipped.
pub fn check_candidate_against_corpus(
    candidate_repo: &str,
    candidate_path: &str,
    candidate_source: &str,
    corpus: &[(String, String, String)],
    config: &OctetSeamCheckConfig,
) -> Vec<OctetSeamDiagnostic> {
    let cfg = &config.analysis;
    let extractor = Analyzer::new(cfg.clone());
    let Some(candidate) = extractor.extract_source(candidate_source) else {
        return Vec::new();
    };

    let mut files: Vec<&(String, String, String)> = corpus
        .iter()
        .filter(|(repo, path, _)| repo != candidate_repo || path != candidate_path)
        .collect();
    files.sort();
    files.dedup_by(|later, first| later.0 == first.0 && later.1 == first.1);

    let mut pool: Vec<IndexedUnit> = Vec::new();
    push_units(cfg, candidate_repo, candidate_path, &candidate, &mut pool);
    let candidate_units = pool.len();
    let mut corpus_shapes: Vec<OwnedTypeSite> = Vec::new();
    push_shapes(
        cfg,
        candidate_repo,
        candidate_path,
        &candidate,
        &mut corpus_shapes,
    );
    let candidate_shapes = corpus_shapes.len();
    for (repo, path, source) in files {
        let Some(extracted) = extractor.extract_source(source) else {
            continue;
        };
        push_units(cfg, repo, path, &extracted, &mut pool);
        if config.include_type_shapes {
            push_shapes(cfg, repo, path, &extracted, &mut corpus_shapes);
        }
    }

    let mut out: Vec<OctetSeamDiagnostic> = candidate_code_matches(cfg, &pool, candidate_units)
        .iter()
        .map(|m| code_diagnostic(&m.left, &m.right, m.exact_ast_match, m.jaccard, config))
        .collect();
    if config.include_type_shapes {
        out.extend(candidate_type_diagnostics(
            config,
            &corpus_shapes,
            candidate_shapes,
        ));
    }
    out
}

/// One unit eligible for scoring, with its sorted, deduplicated shingle set.
struct IndexedUnit {
    unit: CodeUnitRef,
    shingles: Vec<u64>,
}

fn admits(policy: TestPolicy, is_test: bool) -> bool {
    match policy {
        TestPolicy::ExcludeTests => !is_test,
        TestPolicy::IncludeTests => true,
        TestPolicy::TestsOnly => is_test,
    }
}

/// Mirror of [`Analyzer::ingest_extraction`] filtering, with the test policy applied
/// up front.
fn push_units(
    cfg: &AnalysisConfig,
    repo: &str,
    path: &str,
    extracted: &FileExtraction,
    pool: &mut Vec<IndexedUnit>,
) {
    for unit in &extracted.units {
        if !admits(cfg.test_policy, unit.is_test) {
            continue;
        }
        let shingles = compute_shingles_tokens(&unit.normalized_tokens, cfg.shingle_width);
        if shingles.len() < cfg.min_shared_shingles || shingles.is_empty() {
            continue;
        }
        pool.push(IndexedUnit {
            unit: CodeUnitRef {
                repo: repo.to_owned(),
                path: path.to_owned(),
                kind: unit.kind,
                symbol: unit.symbol_name.clone(),
                start_line: unit.start_line,
                end_line: unit.end_line,
                line_count: unit.line_count,
                token_count: unit.normalized_tokens.len(),
                blake3: unit.blake3_hex.clone(),
                strict_blake3: unit.strict_blake3.clone(),
                literal_blake3: unit.literal_blake3.clone(),
                is_test: unit.is_test,
            },
            shingles,
        });
    }
}

fn kind_strength(kind: ExactMatchKind) -> u8 {
    match kind {
        ExactMatchKind::ExactNormalizedAst => 2,
        ExactMatchKind::LiteralParameterized => 1,
        ExactMatchKind::NearClone => 0,
    }
}

fn candidate_match_order(a: &CloneMatch, b: &CloneMatch) -> Ordering {
    b.jaccard
        .total_cmp(&a.jaccard)
        .then_with(|| b.containment.total_cmp(&a.containment))
        .then_with(|| kind_strength(b.exact_ast_match).cmp(&kind_strength(a.exact_ast_match)))
        .then_with(|| canonical_unit_order(&a.left, &b.left))
        .then_with(|| canonical_unit_order(&a.right, &b.right))
}

/// Matches whose `left` is a candidate unit (`pool[..candidate_units]`). Same-file
/// pairs are reported once, anchored at the earlier unit, and only when their line
/// ranges are disjoint.
fn candidate_code_matches(
    cfg: &AnalysisConfig,
    pool: &[IndexedUnit],
    candidate_units: usize,
) -> Vec<CloneMatch> {
    let mut postings: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for (j, indexed) in pool.iter().enumerate() {
        for &h in &indexed.shingles {
            postings.entry(h).or_default().push(j);
        }
    }
    let min_shared = cfg.min_shared_shingles.max(1);
    let mut matches: Vec<CloneMatch> = Vec::new();
    let mut shared_by_unit: BTreeMap<usize, usize> = BTreeMap::new();
    for (ci, cand) in pool.iter().enumerate().take(candidate_units) {
        shared_by_unit.clear();
        for h in &cand.shingles {
            for &j in postings.get(h).map_or(&[][..], Vec::as_slice) {
                let intra_candidate = j < candidate_units;
                if j != ci && (!intra_candidate || j > ci) {
                    *shared_by_unit.entry(j).or_default() += 1;
                }
            }
        }
        for (&j, &shared) in &shared_by_unit {
            let other = &pool[j];
            let (a, b) = (&cand.unit, &other.unit);
            if a.kind != b.kind || shared < min_shared {
                continue;
            }
            if cfg.cross_repo == CrossRepoPolicy::CrossRepoOnly && a.repo == b.repo {
                continue;
            }
            if j < candidate_units && a.start_line <= b.end_line && b.start_line <= a.end_line {
                continue;
            }
            let union = cand.shingles.len() + other.shingles.len() - shared;
            let jaccard = shared as f64 / union.max(1) as f64;
            let containment =
                shared as f64 / cand.shingles.len().min(other.shingles.len()).max(1) as f64;
            let exact = classify_exact(a, b);
            if exact == ExactMatchKind::NearClone
                && jaccard < cfg.min_jaccard
                && containment < cfg.min_containment
            {
                continue;
            }
            matches.push(CloneMatch {
                kind: a.kind,
                jaccard,
                containment,
                shared_shingles: shared,
                exact_ast_match: exact,
                left: a.clone(),
                right: b.clone(),
            });
        }
    }
    matches.sort_by(candidate_match_order);
    if matches!(cfg.block_detection, BlockDetectionPolicy::Enabled { .. }) {
        matches = crate::blocks::filter_redundant_block_matches(matches);
    }
    matches.truncate(cfg.max_matches);
    matches
}

/// A declared type located in a file, borrowed for diagnostics.
struct TypeSite<'a> {
    repo: &'a str,
    path: &'a str,
    name: &'a str,
    line: usize,
    kind: TypeDeclKind,
}

struct OwnedTypeSite {
    repo: String,
    path: String,
    shape: TypeShape,
}

impl OwnedTypeSite {
    fn site(&self) -> TypeSite<'_> {
        TypeSite {
            repo: &self.repo,
            path: &self.path,
            name: &self.shape.name,
            line: self.shape.line,
            kind: self.shape.kind,
        }
    }
}

/// Admitted, non-trivial type shapes (the same filter as structural type clustering).
fn push_shapes(
    cfg: &AnalysisConfig,
    repo: &str,
    path: &str,
    extracted: &FileExtraction,
    out: &mut Vec<OwnedTypeSite>,
) {
    out.extend(
        extracted
            .type_shapes
            .iter()
            .filter(|s| admits(cfg.test_policy, s.is_test))
            .filter(|s| {
                !s.shape_blake3.is_empty() && (s.member_count >= 2 || !s.serde_attrs.is_empty())
            })
            .map(|s| OwnedTypeSite {
                repo: repo.to_owned(),
                path: path.to_owned(),
                shape: s.clone(),
            }),
    );
}

fn type_site_order(a: &OwnedTypeSite, b: &OwnedTypeSite) -> Ordering {
    (
        a.repo.as_str(),
        a.path.as_str(),
        a.shape.line,
        a.shape.name.as_str(),
    )
        .cmp(&(
            b.repo.as_str(),
            b.path.as_str(),
            b.shape.line,
            b.shape.name.as_str(),
        ))
}

/// Type-shape diagnostics for `sites[..candidate_shapes]` against every later site.
fn candidate_type_diagnostics(
    config: &OctetSeamCheckConfig,
    sites: &[OwnedTypeSite],
    candidate_shapes: usize,
) -> Vec<OctetSeamDiagnostic> {
    let mut pairs: Vec<(&OwnedTypeSite, &OwnedTypeSite)> = Vec::new();
    for (ci, cand) in sites.iter().enumerate().take(candidate_shapes) {
        for other in &sites[ci + 1..] {
            if other.shape.kind != cand.shape.kind
                || other.shape.shape_blake3 != cand.shape.shape_blake3
            {
                continue;
            }
            if config.analysis.cross_repo == CrossRepoPolicy::CrossRepoOnly
                && other.repo == cand.repo
            {
                continue;
            }
            pairs.push((cand, other));
        }
    }
    pairs.sort_by(|a, b| type_site_order(a.0, b.0).then_with(|| type_site_order(a.1, b.1)));
    pairs
        .into_iter()
        .take(config.analysis.max_matches)
        .map(|(cand, other)| {
            type_diagnostic(
                &cand.site(),
                &other.site(),
                &cand.shape.canonical_signature,
                config,
            )
        })
        .collect()
}

fn unit_kind_label(kind: UnitKind) -> &'static str {
    match kind {
        UnitKind::Function => "function",
        UnitKind::Method => "method",
        UnitKind::File => "file",
        UnitKind::Block => "block",
    }
}

fn type_kind_label(kind: TypeDeclKind) -> &'static str {
    match kind {
        TypeDeclKind::Struct => "struct",
        TypeDeclKind::Enum => "enum",
        TypeDeclKind::Trait => "trait",
    }
}

fn code_diagnostic(
    primary: &CodeUnitRef,
    counterpart: &CodeUnitRef,
    exact: ExactMatchKind,
    jaccard: f64,
    config: &OctetSeamCheckConfig,
) -> OctetSeamDiagnostic {
    let (rule_id, description) = match exact {
        ExactMatchKind::ExactNormalizedAst => (RULE_EXACT_CLONE, "an exact normalized-AST clone"),
        ExactMatchKind::LiteralParameterized => (
            RULE_LITERAL_CLONE,
            "a clone differing only in literal values",
        ),
        ExactMatchKind::NearClone => (RULE_NEAR_CLONE, "a near clone"),
    };
    OctetSeamDiagnostic {
        rule_id: rule_id.to_owned(),
        severity: config.severity_for(exact),
        repo: primary.repo.clone(),
        path: primary.path.clone(),
        start_line: primary.start_line,
        end_line: primary.end_line,
        symbol: primary.symbol.clone(),
        counterpart_repo: counterpart.repo.clone(),
        counterpart_path: counterpart.path.clone(),
        counterpart_symbol: counterpart.symbol.clone(),
        counterpart_start_line: counterpart.start_line,
        jaccard,
        message: format!(
            "{} `{}` is {description} of `{}` at {}:{}:{} (jaccard {jaccard:.2}); \
             reuse or extract a shared abstraction",
            unit_kind_label(primary.kind),
            primary.symbol,
            counterpart.symbol,
            counterpart.repo,
            counterpart.path,
            counterpart.start_line,
        ),
    }
}

fn type_diagnostic(
    primary: &TypeSite<'_>,
    counterpart: &TypeSite<'_>,
    signature: &str,
    config: &OctetSeamCheckConfig,
) -> OctetSeamDiagnostic {
    OctetSeamDiagnostic {
        rule_id: RULE_TYPE_SHAPE_CLONE.to_owned(),
        severity: config.type_shape_severity,
        repo: primary.repo.to_owned(),
        path: primary.path.to_owned(),
        start_line: primary.line,
        end_line: primary.line,
        symbol: primary.name.to_owned(),
        counterpart_repo: counterpart.repo.to_owned(),
        counterpart_path: counterpart.path.to_owned(),
        counterpart_symbol: counterpart.name.to_owned(),
        counterpart_start_line: counterpart.line,
        jaccard: 1.0,
        message: format!(
            "{} `{}` has the same structural shape as `{}` at {}:{}:{} ({signature}); \
             share one type definition",
            type_kind_label(primary.kind),
            primary.name,
            counterpart.name,
            counterpart.repo,
            counterpart.path,
            counterpart.line,
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SUM_A: &str = "pub fn verify_digest(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {\n    let mut acc = 0usize;\n    for b in input_bytes {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    if expected_hex.is_empty() {\n        return Err(\"empty\".to_owned());\n    }\n    Ok(acc)\n}\n";
    const SUM_B: &str = "pub fn check_hash(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {\n    let mut total = 0usize;\n    for byte in raw_data {\n        total = total.wrapping_add(*byte as usize);\n    }\n    if target_digest.is_empty() {\n        return Err(\"empty\".to_owned());\n    }\n    Ok(total)\n}\n";
    const SUM_LIT: &str = "pub fn check_other(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {\n    let mut total = 7usize;\n    for byte in raw_data {\n        total = total.wrapping_add(*byte as usize);\n    }\n    if target_digest.is_empty() {\n        return Err(\"missing\".to_owned());\n    }\n    Ok(total)\n}\n";
    const UNRELATED: &str = "pub fn render(name: &str) -> String {\n    let mut out = String::new();\n    out.push_str(\"hello \");\n    out.push_str(name);\n    out\n}\n";
    const SHAPE_A: &str = "pub struct WireJobA {\n    pub id: String,\n    pub retries: u32,\n}\n";
    const SHAPE_B: &str = "pub struct WireJobB {\n    pub id: String,\n    pub retries: u32,\n}\n";

    fn config() -> OctetSeamCheckConfig {
        OctetSeamCheckConfig {
            analysis: AnalysisConfig {
                min_fn_tokens: 20,
                min_shared_shingles: 5,
                ..Default::default()
            },
            ..Default::default()
        }
    }

    fn triple(repo: &str, path: &str, source: &str) -> (String, String, String) {
        (repo.to_owned(), path.to_owned(), source.to_owned())
    }

    #[test]
    fn whole_corpus_check_flags_both_sides_with_rule_and_severity() {
        let sources = [
            triple("repo-a", "src/a.rs", SUM_A),
            triple("repo-b", "src/b.rs", SUM_B),
            triple("repo-c", "src/c.rs", UNRELATED),
        ];
        let diags = check_sources_for_seams(&sources, &config());
        assert_eq!(diags.len(), 2, "{diags:#?}");
        assert!(diags.iter().all(|d| d.rule_id == RULE_EXACT_CLONE));
        assert!(diags.iter().all(|d| d.severity == SeamSeverity::Warning));
        let anchored: Vec<(&str, &str)> = diags
            .iter()
            .map(|d| (d.repo.as_str(), d.counterpart_symbol.as_str()))
            .collect();
        assert_eq!(
            anchored,
            [("repo-a", "check_hash"), ("repo-b", "verify_digest")]
        );
        assert_eq!(diags[0].start_line, 1);
        assert_eq!(diags[0].end_line, 10);
    }

    #[test]
    fn type_shape_clones_follow_include_flag_and_severity() {
        let sources = [
            triple("repo-a", "src/a.rs", SHAPE_A),
            triple("repo-b", "src/b.rs", SHAPE_B),
        ];
        let mut cfg = config();
        cfg.type_shape_severity = SeamSeverity::Error;
        let diags = check_sources_for_seams(&sources, &cfg);
        assert_eq!(diags.len(), 2, "{diags:#?}");
        assert!(
            diags
                .iter()
                .all(|d| d.rule_id == RULE_TYPE_SHAPE_CLONE && d.severity == SeamSeverity::Error)
        );
        assert_eq!(diags[0].symbol, "WireJobA");
        assert_eq!(diags[0].counterpart_symbol, "WireJobB");

        cfg.include_type_shapes = false;
        assert!(check_sources_for_seams(&sources, &cfg).is_empty());
    }

    #[test]
    fn candidate_check_reports_only_candidate_anchored_matches() {
        let corpus = [
            triple("repo-a", "src/a.rs", SUM_A),
            triple("repo-c", "src/c.rs", SUM_B),
            triple("repo-c", "src/u.rs", UNRELATED),
        ];
        let diags =
            check_candidate_against_corpus("repo-new", "src/new.rs", SUM_LIT, &corpus, &config());
        assert_eq!(diags.len(), 2, "{diags:#?}");
        assert!(
            diags
                .iter()
                .all(|d| d.repo == "repo-new" && d.path == "src/new.rs")
        );
        assert!(diags.iter().all(|d| d.rule_id == RULE_LITERAL_CLONE));
        let counterparts: Vec<&str> = diags.iter().map(|d| d.counterpart_repo.as_str()).collect();
        assert_eq!(counterparts, ["repo-a", "repo-c"]);
    }

    #[test]
    fn candidate_check_is_not_hidden_by_exact_group_collapse_or_corpus_order() {
        // Five corpus copies form one exact group; a full analysis would star them
        // around one canonical member, but the candidate must see each copy.
        let corpus: Vec<_> = ["r1", "r2", "r3", "r4", "r5"]
            .iter()
            .map(|r| triple(r, "src/lib.rs", SUM_B))
            .collect();
        let forward = check_candidate_against_corpus("cand", "src/x.rs", SUM_A, &corpus, &config());
        let mut reversed_corpus = corpus.clone();
        reversed_corpus.reverse();
        let reversed =
            check_candidate_against_corpus("cand", "src/x.rs", SUM_A, &reversed_corpus, &config());
        assert_eq!(forward.len(), 5);
        assert_eq!(forward, reversed);
    }

    #[test]
    fn candidate_ignores_its_own_previous_version_and_respects_policy() {
        let corpus = [
            triple("repo", "src/x.rs", SUM_B),
            triple("repo", "src/y.rs", SUM_B),
        ];
        let mut cfg = config();
        // Cross-repo only: same-repo corpus files never match.
        assert!(
            check_candidate_against_corpus("repo", "src/x.rs", SUM_A, &corpus, &cfg).is_empty()
        );

        cfg.analysis.cross_repo = CrossRepoPolicy::IncludeSameRepo;
        let diags = check_candidate_against_corpus("repo", "src/x.rs", SUM_A, &corpus, &cfg);
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(diags[0].counterpart_path, "src/y.rs");
    }

    #[test]
    fn candidate_reports_internal_duplicates_once_under_same_repo_policy() {
        let source = format!("{SUM_A}\n{SUM_B}");
        let mut cfg = config();
        cfg.analysis.cross_repo = CrossRepoPolicy::IncludeSameRepo;
        let diags = check_candidate_against_corpus("repo", "src/x.rs", &source, &[], &cfg);
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(diags[0].symbol, "verify_digest");
        assert_eq!(diags[0].counterpart_symbol, "check_hash");
    }

    #[test]
    fn candidate_type_shapes_and_unparsable_input() {
        let corpus = [triple("repo-a", "src/a.rs", SHAPE_A)];
        let diags =
            check_candidate_against_corpus("repo-b", "src/b.rs", SHAPE_B, &corpus, &config());
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(diags[0].rule_id, RULE_TYPE_SHAPE_CLONE);
        assert_eq!(diags[0].symbol, "WireJobB");

        assert!(
            check_candidate_against_corpus(
                "repo-b",
                "src/b.rs",
                "fn broken( {",
                &corpus,
                &config()
            )
            .is_empty()
        );
    }

    #[test]
    fn near_clone_thresholds_gate_candidate_matches() {
        let near = SUM_B.replace(
            "    Ok(total)\n",
            "    let _ = target_digest.len();\n    Ok(total)\n",
        );
        let corpus = [triple("repo-a", "src/a.rs", SUM_A)];
        let diags = check_candidate_against_corpus("repo-b", "src/b.rs", &near, &corpus, &config());
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(diags[0].rule_id, RULE_NEAR_CLONE);
        assert_eq!(diags[0].severity, SeamSeverity::Note);
        assert!(diags[0].jaccard < 1.0);

        let mut strict = config();
        strict.analysis.min_jaccard = 0.99;
        strict.analysis.min_containment = 1.01;
        assert!(
            check_candidate_against_corpus("repo-b", "src/b.rs", &near, &corpus, &strict)
                .is_empty()
        );
    }

    #[test]
    fn diagnostics_serialize_with_kebab_case_severity() {
        let diags = check_sources_for_seams(
            &[
                triple("repo-a", "src/a.rs", SUM_A),
                triple("repo-b", "src/b.rs", SUM_B),
            ],
            &config(),
        );
        let json = serde_json::to_value(&diags[0]).unwrap_or_default();
        assert_eq!(json["severity"], "warning");
        assert_eq!(json["rule_id"], "vein/exact-clone");
    }

    #[test]
    fn snippet_receiver_detection_uses_rust_ast() {
        assert!(snippet_has_top_level_receiver_fn("pub fn a(&self) {}"));
        assert!(snippet_has_top_level_receiver_fn(
            "fn a(&'a mut self, x: u8) {}"
        ));
        assert!(snippet_has_top_level_receiver_fn("fn a(mut self) {}"));
        assert!(snippet_has_top_level_receiver_fn(
            "pub fn a(self: std::pin::Pin<&mut Self>) {}"
        ));
        assert!(snippet_has_top_level_receiver_fn(
            "pub fn checksum<G: Fn(u8) -> usize>(&self, data: &[u8], f: G) -> usize { 0 }"
        ));

        assert!(!snippet_has_top_level_receiver_fn(
            "/// Wraps fn helper(&self)\npub fn free_digest(x: &[u8]) -> usize { x.len() }"
        ));
        assert!(!snippet_has_top_level_receiver_fn(
            "pub fn f() { let _ = \"fn helper(&self)\"; }"
        ));
        assert!(!snippet_has_top_level_receiver_fn(
            "fn a(selfish: u8) {}"
        ));
        assert!(!snippet_has_top_level_receiver_fn(
            "impl Foo { pub fn a(&self) {} }"
        ));
        assert!(!snippet_has_top_level_receiver_fn("let x = 1;"));
    }
}
