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
use crate::fleet_index::{
    FleetExtractionMatch, FleetLeafIndex, FleetTypeEntry, admits_test_policy,
    extract_source_for_fleet_query_for_language,
};
use crate::index::{
    AnalysisConfig, AnalysisReport, BlockDetectionPolicy, CloneMatch, CodeUnitRef, CrossRepoPolicy,
    ExactMatchKind, classify_exact,
};
use crate::intern::compute_shingles_tokens;
use crate::lang::SourceLanguage;
use crate::normalize::{FileExtraction, TypeDeclKind};
use crate::types::TypeShape;
use crate::vein_shared::{exact_kind_str, kind_strength, type_kind_label, unit_kind_label};

/// Rule for units whose normalized ASTs are identical, literals included.
pub const RULE_EXACT_CLONE: &str = "vein/exact-clone";
/// Rule for units identical up to literal values.
pub const RULE_LITERAL_CLONE: &str = "vein/literal-clone";
/// Rule for units above the configured Jaccard/containment thresholds.
pub const RULE_NEAR_CLONE: &str = "vein/near-clone";
/// Rule for `struct`/`enum`/`trait` declarations with identical structural shapes.
pub const RULE_TYPE_SHAPE_CLONE: &str = "vein/type-shape-clone";
/// Rule for candidate code or types duplicating an owned leaf-crate helper/type in a [`FleetLeafIndex`].
pub const RULE_FLEET_LEAF_DUPLICATE: &str = "vein/fleet-leaf-duplicate";
/// Rule for pure Rust functions proven algorithmically equivalent by bounded e-graph saturation.
pub const RULE_ALGO_EQUIV: &str = "vein/algo-equiv";
/// Rule for same-domain pure Rust functions that semantically diverge from their canonical family.
pub const RULE_SEMANTIC_DRIFT: &str = "vein/semantic-drift";
/// Rule for Rust validators/contracts that semantically diverge from their Nickel counterpart.
pub const RULE_RUST_NICKEL_DRIFT: &str = "vein/rust-nickel-drift";

/// Default minimum e-graph IR node count used when [`check_sources_for_seams`] runs
/// algorithmic equivalence checks (`include_algo_equiv: true`).
const DEFAULT_ALGO_EQUIV_MIN_NODES: usize = 3;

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

fn default_algo_equiv_severity() -> SeamSeverity {
    SeamSeverity::Warning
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
    #[serde(default = "default_algo_equiv_severity")]
    pub algo_equiv_severity: SeamSeverity,
    #[serde(default)]
    pub include_algo_equiv: bool,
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
            algo_equiv_severity: default_algo_equiv_severity(),
            include_algo_equiv: false,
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
/// [`crate::normalize::UnitKind::Method`]).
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
/// type cluster and (when `include_algo_equiv`) deduplicated algorithmic equivalences.
/// Sources that fail to parse are skipped.
pub fn check_sources_for_seams(
    sources: &[(String, String, String)],
    config: &OctetSeamCheckConfig,
) -> Vec<OctetSeamDiagnostic> {
    let mut analyzer = Analyzer::new(config.analysis.clone());
    for (repo, path, source) in sources {
        analyzer.ingest_source(repo, path, source);
    }
    let mut out = diagnostics_from_report(&analyzer.finish(), config);
    if config.include_algo_equiv {
        let algo_diags = check_sources_for_algo_equiv(
            sources,
            DEFAULT_ALGO_EQUIV_MIN_NODES,
            config.algo_equiv_severity,
        );
        let prior_len = out.len();
        for diag in algo_diags {
            if config.analysis.cross_repo == CrossRepoPolicy::CrossRepoOnly
                && diag.repo == diag.counterpart_repo
            {
                continue;
            }
            if out[..prior_len]
                .iter()
                .any(|prior| prior_covers_algo_diag(prior, &diag))
            {
                continue;
            }
            out.push(diag);
        }
    }
    out
}

/// Analyze `(repo, path, source)` triples for pure Rust functions that are algorithmically
/// equivalent under bounded e-graph saturation (including non-syntactic rewrites such as
/// imperative `for` loops vs `.bytes().all(...)`).
///
/// Emits deterministic, sorted [`OctetSeamDiagnostic`] pairs anchored on both sides with
/// [`RULE_ALGO_EQUIV`] and `jaccard = 1.0`. Sources that fail to parse are skipped.
pub fn check_sources_for_algo_equiv(
    sources: &[(String, String, String)],
    min_nodes: usize,
    severity: SeamSeverity,
) -> Vec<OctetSeamDiagnostic> {
    let matches = crate::algo_equiv::find_algorithmic_equivalences(sources, min_nodes);
    let mut out = Vec::with_capacity(matches.len() * 2);
    for m in &matches {
        let has_lean_proof = m.lean_proof.is_some();
        let left = AlgoDiagSide {
            repo: &m.left_repo,
            path: &m.left_path,
            symbol: &m.left_symbol,
            line: m.left_line,
        };
        let right = AlgoDiagSide {
            repo: &m.right_repo,
            path: &m.right_path,
            symbol: &m.right_symbol,
            line: m.right_line,
        };
        out.push(algo_equiv_diagnostic(
            left,
            right,
            m.syntactic_match,
            has_lean_proof,
            severity,
        ));
        out.push(algo_equiv_diagnostic(
            right,
            left,
            m.syntactic_match,
            has_lean_proof,
            severity,
        ));
    }
    out.sort_by(algo_diag_order);
    out.dedup_by(|later, first| algo_diag_key(later) == algo_diag_key(first));
    out
}

/// Pure, zero-I/O semantic-drift lint entry point for `cargo-octet`.
///
/// Discovers same-signature, non-equivalent pure Rust function families via
/// [`crate::semantic_drift::find_semantic_drift_candidates`], filters out intentional
/// integer-length-only differences ([`crate::semantic_drift::is_length_constant_only_diff`]),
/// and requires domain-name affinity ([`crate::semantic_drift::has_domain_name_affinity`])
/// so `cargo-octet` stays zero-false-positive without spawning Lean 4.
///
/// Emits deterministic, sorted [`OctetSeamDiagnostic`] entries anchored on each drifting
/// site with [`RULE_SEMANTIC_DRIFT`].
pub fn check_sources_for_semantic_drift(
    sources: &[(String, String, String)],
    min_nodes: usize,
    min_similarity: f64,
    severity: SeamSeverity,
) -> Vec<OctetSeamDiagnostic> {
    let config = crate::semantic_drift::SemanticDriftConfig {
        min_nodes,
        min_similarity,
    };
    let candidates = crate::semantic_drift::find_semantic_drift_candidates(sources, &config);
    let mut out = Vec::new();
    for cand in &candidates {
        if crate::semantic_drift::is_length_constant_only_diff(&cand.canonical_ir, &cand.drift_ir) {
            continue;
        }
        if !crate::semantic_drift::has_domain_name_affinity(
            &cand.canonical_sites,
            &cand.drift_sites,
            &cand.shared_names,
        ) {
            continue;
        }
        let Some(canonical) = cand.canonical_sites.first() else {
            continue;
        };
        let shared_note = if cand.shared_names.is_empty() {
            String::new()
        } else {
            format!(" (shared name: {})", cand.shared_names.join(", "))
        };
        for drift in &cand.drift_sites {
            out.push(OctetSeamDiagnostic {
                rule_id: RULE_SEMANTIC_DRIFT.to_owned(),
                severity,
                repo: drift.repo.clone(),
                path: drift.path.clone(),
                start_line: drift.line,
                end_line: drift.line,
                symbol: drift.symbol.clone(),
                counterpart_repo: canonical.repo.clone(),
                counterpart_path: canonical.path.clone(),
                counterpart_symbol: canonical.symbol.clone(),
                counterpart_start_line: canonical.line,
                jaccard: cand.token_similarity,
                message: format!(
                    "function `{}` semantically diverges from {} canonical site(s) led by `{}` \
                     at {}:{}:{} (ir_similarity={:.2}){shared_note}; align or delegate to the \
                     canonical implementation (run `vein --find-semantic-drift` for a Lean 4 \
                     counterexample witness)",
                    drift.symbol,
                    cand.canonical_sites.len(),
                    canonical.symbol,
                    canonical.repo,
                    canonical.path,
                    canonical.line,
                    cand.token_similarity,
                ),
            });
        }
    }
    out.sort_by(algo_diag_order);
    out.dedup_by(|later, first| algo_diag_key(later) == algo_diag_key(first));
    out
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
    let candidate_lang = SourceLanguage::from_path(candidate_path).unwrap_or(SourceLanguage::Rust);
    let Some(candidate) = extractor.extract_source_for_language(candidate_lang, candidate_source)
    else {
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
        let lang = SourceLanguage::from_path(path).unwrap_or(SourceLanguage::Rust);
        let Some(extracted) = extractor.extract_source_for_language(lang, source) else {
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

/// Check a batch of `(repo, path, source)` triples against a pre-built [`FleetLeafIndex`].
///
/// Every returned diagnostic is anchored in one of `sources`, uses
/// [`RULE_FLEET_LEAF_DUPLICATE`], and picks the single best leaf-crate match per
/// candidate function or type. Sources belonging to an indexed leaf crate never
/// flag against themselves, and output is independent of input slice ordering.
pub fn check_sources_against_fleet_index(
    sources: &[(String, String, String)],
    index: &FleetLeafIndex,
    config: &OctetSeamCheckConfig,
) -> Vec<OctetSeamDiagnostic> {
    let mut ordered: Vec<&(String, String, String)> = sources.iter().collect();
    ordered.sort();
    ordered.dedup_by(|later, first| later.0 == first.0 && later.1 == first.1);

    let mut code_diags: Vec<(ExactMatchKind, OctetSeamDiagnostic)> = Vec::new();
    let mut type_diags: Vec<OctetSeamDiagnostic> = Vec::new();

    for (repo, path, source) in ordered {
        if crate::is_generated_source(source) {
            continue;
        }
        collect_fleet_index_diagnostics(
            repo,
            path,
            source,
            index,
            config,
            &mut code_diags,
            &mut type_diags,
        );
    }

    finalize_fleet_diagnostics(code_diags, type_diags, config.analysis.max_matches)
}

/// Check one candidate Rust file at `(candidate_repo, candidate_path)` against a
/// pre-built [`FleetLeafIndex`].
///
/// Uses the leaf-index token floor so tiny helpers (such as `hex_nibble` or
/// `is_blake3_hex`) are detected immediately with an actionable 1-line delegation
/// message pointing to the owning leaf crate. Unparsable sources yield no diagnostics.
pub fn check_candidate_against_fleet_index(
    candidate_repo: &str,
    candidate_path: &str,
    candidate_source: &str,
    index: &FleetLeafIndex,
    config: &OctetSeamCheckConfig,
) -> Vec<OctetSeamDiagnostic> {
    let mut code_diags: Vec<(ExactMatchKind, OctetSeamDiagnostic)> = Vec::new();
    let mut type_diags: Vec<OctetSeamDiagnostic> = Vec::new();
    collect_fleet_index_diagnostics(
        candidate_repo,
        candidate_path,
        candidate_source,
        index,
        config,
        &mut code_diags,
        &mut type_diags,
    );
    finalize_fleet_diagnostics(code_diags, type_diags, config.analysis.max_matches)
}

fn collect_fleet_index_diagnostics(
    candidate_repo: &str,
    candidate_path: &str,
    candidate_source: &str,
    index: &FleetLeafIndex,
    config: &OctetSeamCheckConfig,
    code_diags: &mut Vec<(ExactMatchKind, OctetSeamDiagnostic)>,
    type_diags: &mut Vec<OctetSeamDiagnostic>,
) {
    let lang = SourceLanguage::from_path(candidate_path).unwrap_or(SourceLanguage::Rust);
    let Some(extracted) =
        extract_source_for_fleet_query_for_language(lang, candidate_source, &config.analysis)
    else {
        return;
    };

    for m in index.query_extraction(candidate_repo, &extracted, &config.analysis) {
        let kind = m.best_match.match_kind;
        code_diags.push((
            kind,
            fleet_code_diagnostic(candidate_repo, candidate_path, &m, config),
        ));
    }

    if config.include_type_shapes {
        for shape in &extracted.type_shapes {
            if !admits_test_policy(config.analysis.test_policy, shape.is_test) {
                continue;
            }
            if let Some(best) = index
                .query_type_shape(candidate_repo, shape)
                .into_iter()
                .next()
            {
                type_diags.push(fleet_type_diagnostic(
                    candidate_repo,
                    candidate_path,
                    shape,
                    &best.entry,
                    config,
                ));
            }
        }
    }
}

fn finalize_fleet_diagnostics(
    mut code_diags: Vec<(ExactMatchKind, OctetSeamDiagnostic)>,
    mut type_diags: Vec<OctetSeamDiagnostic>,
    max_matches: usize,
) -> Vec<OctetSeamDiagnostic> {
    code_diags.sort_by(|(ka, a), (kb, b)| {
        kind_strength(*kb)
            .cmp(&kind_strength(*ka))
            .then_with(|| b.jaccard.total_cmp(&a.jaccard))
            .then_with(|| fleet_diag_site_order(a, b))
    });
    type_diags.sort_by(fleet_diag_site_order);

    let mut out: Vec<OctetSeamDiagnostic> = code_diags
        .into_iter()
        .take(max_matches)
        .map(|(_, d)| d)
        .collect();
    out.extend(type_diags.into_iter().take(max_matches));
    out
}

fn fleet_diag_site_order(a: &OctetSeamDiagnostic, b: &OctetSeamDiagnostic) -> Ordering {
    (
        a.repo.as_str(),
        a.path.as_str(),
        a.start_line,
        a.end_line,
        a.symbol.as_str(),
        a.counterpart_symbol.as_str(),
    )
        .cmp(&(
            b.repo.as_str(),
            b.path.as_str(),
            b.start_line,
            b.end_line,
            b.symbol.as_str(),
            b.counterpart_symbol.as_str(),
        ))
}

fn fleet_code_diagnostic(
    repo: &str,
    path: &str,
    matched: &FleetExtractionMatch,
    config: &OctetSeamCheckConfig,
) -> OctetSeamDiagnostic {
    let entry = &matched.best_match.entry;
    let kind = matched.best_match.match_kind;
    let jaccard = matched.best_match.jaccard;
    OctetSeamDiagnostic {
        rule_id: RULE_FLEET_LEAF_DUPLICATE.to_owned(),
        severity: config.severity_for(kind),
        repo: repo.to_owned(),
        path: path.to_owned(),
        start_line: matched.candidate_start_line,
        end_line: matched.candidate_end_line,
        symbol: matched.candidate_symbol.clone(),
        counterpart_repo: entry.package_name.clone(),
        counterpart_path: entry.source_path.clone(),
        counterpart_symbol: entry.qualified_path.clone(),
        counterpart_start_line: entry.start_line,
        jaccard,
        message: format!(
            "duplicates owned leaf crate helper `{}` ({}; jaccard={jaccard:.2}) — \
             delegate to `{}(...)` (add `{}` dependency if needed) instead of reimplementing",
            entry.qualified_path,
            exact_kind_str(kind),
            entry.qualified_path,
            entry.package_name,
        ),
    }
}

fn fleet_type_diagnostic(
    repo: &str,
    path: &str,
    shape: &TypeShape,
    entry: &FleetTypeEntry,
    config: &OctetSeamCheckConfig,
) -> OctetSeamDiagnostic {
    OctetSeamDiagnostic {
        rule_id: RULE_FLEET_LEAF_DUPLICATE.to_owned(),
        severity: config.type_shape_severity,
        repo: repo.to_owned(),
        path: path.to_owned(),
        start_line: shape.line,
        end_line: shape.line,
        symbol: shape.name.clone(),
        counterpart_repo: entry.package_name.clone(),
        counterpart_path: entry.source_path.clone(),
        counterpart_symbol: entry.qualified_path.clone(),
        counterpart_start_line: entry.line,
        jaccard: 1.0,
        message: format!(
            "duplicates owned leaf crate {} `{}` (type-shape; jaccard=1.00) — \
             reuse `{}` (add `{}` dependency if needed) instead of redefining",
            type_kind_label(entry.kind),
            entry.qualified_path,
            entry.qualified_path,
            entry.package_name,
        ),
    }
}

/// One unit eligible for scoring, with its sorted, deduplicated shingle set.
struct IndexedUnit {
    unit: CodeUnitRef,
    shingles: Vec<u64>,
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
        if !admits_test_policy(cfg.test_policy, unit.is_test) {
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
                role: Default::default(),
                visibility: unit.visibility,
                package_name: None,
            },
            shingles,
        });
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
            .filter(|s| admits_test_policy(cfg.test_policy, s.is_test))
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

#[derive(Clone, Copy)]
struct AlgoDiagSide<'a> {
    repo: &'a str,
    path: &'a str,
    symbol: &'a str,
    line: usize,
}

fn algo_equiv_diagnostic(
    primary: AlgoDiagSide<'_>,
    counterpart: AlgoDiagSide<'_>,
    syntactic_match: bool,
    has_lean_proof: bool,
    severity: SeamSeverity,
) -> OctetSeamDiagnostic {
    let match_kind = if syntactic_match {
        "syntactic"
    } else {
        "non-syntactic"
    };
    let proof_note = if has_lean_proof {
        " (Lean 4 equivalence proof synthesized)"
    } else {
        ""
    };
    OctetSeamDiagnostic {
        rule_id: RULE_ALGO_EQUIV.to_owned(),
        severity,
        repo: primary.repo.to_owned(),
        path: primary.path.to_owned(),
        start_line: primary.line,
        end_line: primary.line,
        symbol: primary.symbol.to_owned(),
        counterpart_repo: counterpart.repo.to_owned(),
        counterpart_path: counterpart.path.to_owned(),
        counterpart_symbol: counterpart.symbol.to_owned(),
        counterpart_start_line: counterpart.line,
        jaccard: 1.0,
        message: format!(
            "function `{}` is algorithmically equivalent ({match_kind}) to `{}` at {}:{}:{}{proof_note}; \
             consolidate behind a single shared implementation",
            primary.symbol,
            counterpart.symbol,
            counterpart.repo,
            counterpart.path,
            counterpart.line,
        ),
    }
}

fn algo_diag_key(d: &OctetSeamDiagnostic) -> (&str, &str, usize, &str, &str, &str, usize, &str) {
    (
        d.repo.as_str(),
        d.path.as_str(),
        d.start_line,
        d.symbol.as_str(),
        d.counterpart_repo.as_str(),
        d.counterpart_path.as_str(),
        d.counterpart_start_line,
        d.counterpart_symbol.as_str(),
    )
}

fn algo_diag_order(a: &OctetSeamDiagnostic, b: &OctetSeamDiagnostic) -> Ordering {
    algo_diag_key(a).cmp(&algo_diag_key(b))
}

fn short_symbol(symbol: &str) -> &str {
    symbol.rsplit("::").next().unwrap_or(symbol)
}

fn prior_covers_algo_diag(prior: &OctetSeamDiagnostic, algo: &OctetSeamDiagnostic) -> bool {
    prior.rule_id != RULE_TYPE_SHAPE_CLONE
        && prior.repo == algo.repo
        && prior.path == algo.path
        && prior.counterpart_repo == algo.counterpart_repo
        && prior.counterpart_path == algo.counterpart_path
        && short_symbol(&prior.symbol) == algo.symbol
        && short_symbol(&prior.counterpart_symbol) == algo.counterpart_symbol
        && (prior.start_line..=prior.end_line).contains(&algo.start_line)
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
        assert!(!snippet_has_top_level_receiver_fn("fn a(selfish: u8) {}"));
        assert!(!snippet_has_top_level_receiver_fn(
            "impl Foo { pub fn a(&self) {} }"
        ));
        assert!(!snippet_has_top_level_receiver_fn("let x = 1;"));
    }

    fn fleet_test_index() -> FleetLeafIndex {
        use crate::fleet_index::LeafCrateInput;

        let content_identity_lib = r#"
mod hex;
pub use hex::{hex_nibble, is_blake3_hex, is_prefixed_blake3};

pub struct DigestEnvelope {
    pub algorithm: String,
    pub digest_hex: String,
}

fn private_leaf_only(b: u8) -> bool {
    b == b'0' || b == b'1'
}
"#;
        let content_identity_hex = r#"
pub fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

pub fn is_prefixed_blake3(s: &str, prefix: &str) -> bool {
    s.strip_prefix(prefix)
        .is_some_and(|rest| rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))
}
"#;
        let secret_screen_lib = r#"
pub fn is_secret_value(s: &str) -> bool {
    let trimmed = s.trim();
    trimmed.starts_with("sk-")
        || trimmed.starts_with("ghp_")
        || trimmed.starts_with("AIza")
}

pub fn tiny_ten_tok(x: u8) -> bool {
    x == 1
}
"#;
        FleetLeafIndex::build(
            &[
                LeafCrateInput {
                    crate_name: "content_identity_core".to_owned(),
                    package_name: "content-identity-core".to_owned(),
                    repo: "content-identity-core".to_owned(),
                    files: vec![
                        ("src/lib.rs".to_owned(), content_identity_lib.to_owned()),
                        ("src/hex.rs".to_owned(), content_identity_hex.to_owned()),
                    ],
                },
                LeafCrateInput {
                    crate_name: "secret_screen_core".to_owned(),
                    package_name: "secret-screen-core".to_owned(),
                    repo: "secret-screen-core".to_owned(),
                    files: vec![("src/lib.rs".to_owned(), secret_screen_lib.to_owned())],
                },
            ],
            &AnalysisConfig::default(),
        )
    }

    #[test]
    fn fleet_gate_catches_duplicated_leaf_helpers_including_tiny_functions() {
        let index = fleet_test_index();
        let candidate = r#"
fn parse_nibble(ch: u8) -> Option<u8> {
    match ch {
        b'0'..=b'9' => Some(ch - b'0'),
        b'a'..=b'f' => Some(ch - b'a' + 10),
        b'A'..=b'F' => Some(ch - b'A' + 10),
        _ => None,
    }
}

fn check_digest(val: &str) -> bool {
    val.len() == 64 && val.bytes().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

pub fn looks_like_secret(raw: &str) -> bool {
    let clean = raw.trim();
    clean.starts_with("sk-")
        || clean.starts_with("ghp_")
        || clean.starts_with("AIza")
}

fn tiny_dup(n: u8) -> bool {
    n == 1
}

fn unrelated_short(s: &str) -> bool {
    s.is_empty()
}
"#;
        // Default config has min_fn_tokens = 45, min_shared_shingles = 10 — tiny helpers MUST still fire!
        let diags = check_candidate_against_fleet_index(
            "cairn",
            "src/hash.rs",
            candidate,
            &index,
            &OctetSeamCheckConfig::default(),
        );
        let symbols: Vec<(&str, &str, &str)> = diags
            .iter()
            .map(|d| {
                (
                    d.symbol.as_str(),
                    d.counterpart_repo.as_str(),
                    d.counterpart_symbol.as_str(),
                )
            })
            .collect();
        assert_eq!(
            symbols,
            vec![
                (
                    "parse_nibble",
                    "content-identity-core",
                    "content_identity_core::hex_nibble",
                ),
                (
                    "check_digest",
                    "content-identity-core",
                    "content_identity_core::is_blake3_hex",
                ),
                (
                    "looks_like_secret",
                    "secret-screen-core",
                    "secret_screen_core::is_secret_value",
                ),
                (
                    "tiny_dup",
                    "secret-screen-core",
                    "secret_screen_core::tiny_ten_tok",
                ),
            ],
            "{diags:#?}"
        );
        for d in &diags {
            assert_eq!(d.rule_id, RULE_FLEET_LEAF_DUPLICATE);
            assert_eq!(d.repo, "cairn");
            assert_eq!(d.path, "src/hash.rs");
            assert_eq!(d.severity, SeamSeverity::Warning);
            assert!((d.jaccard - 1.0).abs() < 1e-9);
            assert!(
                d.message.contains("duplicates owned leaf crate helper"),
                "{}",
                d.message
            );
            assert!(d.message.contains("delegate to `"), "{}", d.message);
            assert!(d.message.contains("dependency if needed"), "{}", d.message);
        }
        assert_eq!(
            diags[0].message,
            "duplicates owned leaf crate helper `content_identity_core::hex_nibble` \
             (exact-normalized-ast; jaccard=1.00) — delegate to \
             `content_identity_core::hex_nibble(...)` (add `content-identity-core` \
             dependency if needed) instead of reimplementing"
        );
    }

    #[test]
    fn fleet_gate_check_sources_is_order_independent_and_handles_types() {
        let index = fleet_test_index();
        let src_a = r#"
fn local_secret(v: &str) -> bool {
    let t = v.trim();
    t.starts_with("tok_")
        || t.starts_with("pat_")
        || t.starts_with("key_")
}
"#;
        let src_b = r#"
pub struct LocalEnvelope {
    pub digest_hex: String,
    pub algorithm: String,
}
"#;
        let forward_sources = [
            triple("repo-a", "src/sec.rs", src_a),
            triple("repo-b", "src/env.rs", src_b),
        ];
        let reversed_sources = [
            triple("repo-b", "src/env.rs", src_b),
            triple("repo-a", "src/sec.rs", src_a),
        ];
        let mut cfg = OctetSeamCheckConfig::default();
        let fwd = check_sources_against_fleet_index(&forward_sources, &index, &cfg);
        let rev = check_sources_against_fleet_index(&reversed_sources, &index, &cfg);
        assert_eq!(fwd, rev);
        assert_eq!(fwd.len(), 2, "{fwd:#?}");
        assert_eq!(fwd[0].symbol, "local_secret");
        assert_eq!(fwd[0].rule_id, RULE_FLEET_LEAF_DUPLICATE);
        assert!(
            fwd[0].message.contains("literal-parameterized"),
            "{}",
            fwd[0].message
        );
        assert_eq!(fwd[1].symbol, "LocalEnvelope");
        assert_eq!(fwd[1].rule_id, RULE_FLEET_LEAF_DUPLICATE);
        assert_eq!(
            fwd[1].counterpart_symbol,
            "content_identity_core::DigestEnvelope"
        );
        assert!(fwd[1].message.contains("type-shape"), "{}", fwd[1].message);

        cfg.include_type_shapes = false;
        let without_types = check_sources_against_fleet_index(&forward_sources, &index, &cfg);
        assert_eq!(without_types.len(), 1);
        assert_eq!(without_types[0].symbol, "local_secret");
    }

    #[test]
    fn fleet_gate_never_flags_leaf_crate_against_itself_or_private_leaf_helpers() {
        let index = fleet_test_index();
        let cfg = OctetSeamCheckConfig::default();
        let self_src = r#"
pub fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub struct DigestEnvelope {
    pub algorithm: String,
    pub digest_hex: String,
}
"#;
        assert!(
            check_candidate_against_fleet_index(
                "content-identity-core",
                "src/hex.rs",
                self_src,
                &index,
                &cfg,
            )
            .is_empty()
        );

        // Duplicating a private helper in the leaf crate must NOT fire because it is not indexed.
        let private_dup = "fn other_private(c: u8) -> bool { c == b'0' || c == b'1' }";
        assert!(
            check_candidate_against_fleet_index(
                "other-repo",
                "src/lib.rs",
                private_dup,
                &index,
                &cfg,
            )
            .is_empty()
        );
    }

    #[test]
    fn fleet_gate_picks_single_best_match_deterministically_on_tie() {
        use crate::fleet_index::LeafCrateInput;

        let shared_fn = r#"
pub fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
"#;
        let index = FleetLeafIndex::build(
            &[
                LeafCrateInput {
                    crate_name: "zeta_core".to_owned(),
                    package_name: "zeta-core".to_owned(),
                    repo: "zeta-core".to_owned(),
                    files: vec![("src/lib.rs".to_owned(), shared_fn.to_owned())],
                },
                LeafCrateInput {
                    crate_name: "alpha_core".to_owned(),
                    package_name: "alpha-core".to_owned(),
                    repo: "alpha-core".to_owned(),
                    files: vec![("src/lib.rs".to_owned(), shared_fn.to_owned())],
                },
            ],
            &AnalysisConfig::default(),
        );
        let diags = check_candidate_against_fleet_index(
            "consumer",
            "src/lib.rs",
            shared_fn,
            &index,
            &OctetSeamCheckConfig::default(),
        );
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].counterpart_symbol, "alpha_core::hex_nibble");
    }

    #[test]
    fn fleet_gate_detects_near_clone_with_note_severity() {
        let index = fleet_test_index();
        let near_secret = r#"
fn check_api_secret(raw: &str) -> bool {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return false;
    }
    trimmed.starts_with("sk-")
        || trimmed.starts_with("ghp_")
        || trimmed.starts_with("AIza")
}
"#;
        let diags = check_candidate_against_fleet_index(
            "consumer",
            "src/secret.rs",
            near_secret,
            &index,
            &OctetSeamCheckConfig::default(),
        );
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(diags[0].rule_id, RULE_FLEET_LEAF_DUPLICATE);
        assert_eq!(diags[0].severity, SeamSeverity::Note);
        assert_eq!(
            diags[0].counterpart_symbol,
            "secret_screen_core::is_secret_value"
        );
        assert!(diags[0].jaccard > 0.5 && diags[0].jaccard < 1.0);
        assert!(
            diags[0].message.contains("near-clone"),
            "{}",
            diags[0].message
        );
    }

    #[test]
    fn algo_equiv_detects_non_syntactic_loop_vs_iter_all_across_files() {
        let loop_src = r#"
pub fn check_hex_loop(s: &str) -> bool {
    for b in s.bytes() {
        if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
            return false;
        }
    }
    true
}
"#;
        let iter_src = r#"
pub fn check_hex_all(input: &str) -> bool {
    input.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}
"#;
        let sources = [
            triple("repo-a", "src/loop_impl.rs", loop_src),
            triple("repo-b", "src/iter_impl.rs", iter_src),
        ];
        let diags = check_sources_for_algo_equiv(&sources, 3, SeamSeverity::Error);
        assert_eq!(diags.len(), 2, "{diags:#?}");
        assert!(diags.iter().all(|d| d.rule_id == RULE_ALGO_EQUIV));
        assert!(diags.iter().all(|d| d.severity == SeamSeverity::Error));
        assert!(diags.iter().all(|d| (d.jaccard - 1.0).abs() < 1e-9));
        assert_eq!(diags[0].repo, "repo-a");
        assert_eq!(diags[0].symbol, "check_hex_loop");
        assert_eq!(diags[0].counterpart_repo, "repo-b");
        assert_eq!(diags[0].counterpart_symbol, "check_hex_all");
        assert_eq!(diags[1].repo, "repo-b");
        assert_eq!(diags[1].symbol, "check_hex_all");
        assert_eq!(diags[1].counterpart_repo, "repo-a");
        assert_eq!(diags[1].counterpart_symbol, "check_hex_loop");
        for d in &diags {
            assert!(d.message.contains("non-syntactic"), "{}", d.message);
            assert!(
                d.message.contains("Lean 4 equivalence proof synthesized"),
                "{}",
                d.message
            );
        }

        // Order-independence check.
        let reversed = [sources[1].clone(), sources[0].clone()];
        assert_eq!(
            diags,
            check_sources_for_algo_equiv(&reversed, 3, SeamSeverity::Error)
        );

        // Default `check_sources_for_seams` keeps `include_algo_equiv: false` (opt-in).
        let mut cfg = OctetSeamCheckConfig::default();
        assert!(
            check_sources_for_seams(&sources, &cfg)
                .iter()
                .all(|d| d.rule_id != RULE_ALGO_EQUIV)
        );

        // Opting in surfaces `RULE_ALGO_EQUIV` through `check_sources_for_seams`.
        cfg.include_algo_equiv = true;
        cfg.algo_equiv_severity = SeamSeverity::Warning;
        let opted_in = check_sources_for_seams(&sources, &cfg);
        let algo_only: Vec<_> = opted_in
            .iter()
            .filter(|d| d.rule_id == RULE_ALGO_EQUIV)
            .collect();
        assert_eq!(algo_only.len(), 2, "{opted_in:#?}");
        assert!(
            algo_only
                .iter()
                .all(|d| d.severity == SeamSeverity::Warning)
        );
    }

    #[test]
    fn check_sources_for_seams_deduplicates_algo_equiv_against_syntactic_clones() {
        let same_fn_a = r#"
pub fn verify_hex_a(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
"#;
        let same_fn_b = r#"
pub fn verify_hex_b(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}
"#;
        let sources = [
            triple("repo-a", "src/a.rs", same_fn_a),
            triple("repo-b", "src/b.rs", same_fn_b),
        ];
        let mut cfg = OctetSeamCheckConfig {
            analysis: AnalysisConfig {
                min_fn_tokens: 10,
                min_shared_shingles: 3,
                ..Default::default()
            },
            include_algo_equiv: true,
            ..Default::default()
        };
        let diags = check_sources_for_seams(&sources, &cfg);
        assert_eq!(
            diags
                .iter()
                .filter(|d| d.rule_id == RULE_EXACT_CLONE)
                .count(),
            2,
            "{diags:#?}"
        );
        assert_eq!(
            diags
                .iter()
                .filter(|d| d.rule_id == RULE_ALGO_EQUIV)
                .count(),
            0,
            "syntactic clones already reported must not emit duplicate RULE_ALGO_EQUIV: {diags:#?}"
        );

        // Same-repo pairs are excluded when `CrossRepoOnly`.
        let same_repo = [
            triple("repo-a", "src/a.rs", same_fn_a),
            triple(
                "repo-a",
                "src/b.rs",
                "pub fn verify_hex_loop(s: &str) -> bool { if s.len() != 64 { return false; } for b in s.bytes() { if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) { return false; } } true }\n",
            ),
        ];
        assert!(
            check_sources_for_seams(&same_repo, &cfg)
                .iter()
                .all(|d| d.rule_id != RULE_ALGO_EQUIV)
        );
        cfg.analysis.cross_repo = CrossRepoPolicy::IncludeSameRepo;
        assert_eq!(
            check_sources_for_seams(&same_repo, &cfg)
                .iter()
                .filter(|d| d.rule_id == RULE_ALGO_EQUIV)
                .count(),
            2
        );
    }

    #[test]
    fn octet_seam_check_config_deserializes_legacy_json_without_algo_equiv_fields() {
        let legacy_json = serde_json::json!({
            "analysis": AnalysisConfig::default(),
            "exact_severity": "warning",
            "literal_severity": "warning",
            "near_severity": "note",
            "type_shape_severity": "note",
            "include_type_shapes": true
        });
        let parsed: OctetSeamCheckConfig =
            serde_json::from_value(legacy_json).expect("legacy JSON must deserialize");
        assert_eq!(parsed.algo_equiv_severity, SeamSeverity::Warning);
        assert!(!parsed.include_algo_equiv);
        assert!(parsed.include_type_shapes);
    }

    #[test]
    fn semantic_drift_rule_flags_uppercase_hex_drift_and_is_order_independent() {
        assert_eq!(RULE_SEMANTIC_DRIFT, "vein/semantic-drift");
        assert_eq!(RULE_RUST_NICKEL_DRIFT, "vein/rust-nickel-drift");

        let canonical_a = r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
"#;
        let canonical_b = r#"
pub fn valid_digest(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
"#;
        let drift_uppercase = r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit())
}
"#;
        let sources = [
            triple("repo-a", "src/a.rs", canonical_a),
            triple("repo-b", "src/b.rs", canonical_b),
            triple("repo-c", "src/drift.rs", drift_uppercase),
        ];
        let diags = check_sources_for_semantic_drift(&sources, 3, 0.55, SeamSeverity::Error);
        assert_eq!(diags.len(), 1, "{diags:#?}");
        let d = &diags[0];
        assert_eq!(d.rule_id, RULE_SEMANTIC_DRIFT);
        assert_eq!(d.severity, SeamSeverity::Error);
        assert_eq!(d.repo, "repo-c");
        assert_eq!(d.path, "src/drift.rs");
        assert_eq!(d.symbol, "is_blake3_hex");
        assert_eq!(d.counterpart_repo, "repo-a");
        assert_eq!(d.counterpart_symbol, "is_blake3_hex");
        assert!(d.message.contains("2 canonical site(s)"), "{}", d.message);
        assert!(d.message.contains("is_blake3_hex"), "{}", d.message);

        let mut reversed = sources.to_vec();
        reversed.reverse();
        assert_eq!(
            diags,
            check_sources_for_semantic_drift(&reversed, 3, 0.55, SeamSeverity::Error)
        );
    }

    #[test]
    fn semantic_drift_rule_suppresses_length_constant_only_and_cross_domain_pairs() {
        // 1. 40-char SHA-1 vs 64-char BLAKE3 length-constant-only diff must be suppressed.
        let len_64 = r#"
pub fn is_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
"#;
        let len_40 = r#"
pub fn is_hex(v: &str) -> bool {
    v.len() == 40 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
"#;
        let len_sources = [
            triple("repo-a", "src/blake3.rs", len_64),
            triple("repo-b", "src/sha1.rs", len_40),
        ];
        let raw_len_cands = crate::semantic_drift::find_semantic_drift_candidates(
            &len_sources,
            &crate::semantic_drift::SemanticDriftConfig {
                min_nodes: 3,
                min_similarity: 0.55,
            },
        );
        assert!(
            !raw_len_cands.is_empty(),
            "precondition: raw candidate discovery should see the 40-vs-64 pair"
        );
        assert!(
            check_sources_for_semantic_drift(&len_sources, 3, 0.55, SeamSeverity::Warning)
                .is_empty()
        );

        // 2. Cross-domain pair (`is_valid_derivation_name` vs `identifier`) must be suppressed.
        let ident_fn = r#"
pub fn identifier(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
"#;
        let drv_fn = r#"
pub fn is_valid_derivation_name(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}
"#;
        let cross_domain_sources = [
            triple("repo-a", "src/ident.rs", ident_fn),
            triple("repo-b", "src/drv.rs", drv_fn),
        ];
        let raw_cross_cands = crate::semantic_drift::find_semantic_drift_candidates(
            &cross_domain_sources,
            &crate::semantic_drift::SemanticDriftConfig {
                min_nodes: 3,
                min_similarity: 0.55,
            },
        );
        assert!(
            !raw_cross_cands.is_empty(),
            "precondition: raw candidate discovery should see the cross-domain pair"
        );
        assert!(
            check_sources_for_semantic_drift(
                &cross_domain_sources,
                3,
                0.55,
                SeamSeverity::Warning,
            )
            .is_empty()
        );
    }
}
