//! Pure, zero-I/O Store-Node Promotion Manifest (`vein-store-promotions/v1`).
//!
//! Translates an [`AnalysisReport`] into a deterministic, ROI- and removable-byte-ranked
//! list of disjoint-span promotion candidates consumable by downstream tools such as
//! Noble's `noble store reflect` CLI.

use std::collections::{BTreeMap, BTreeSet};

use crate::cluster::{canonical_unit_order, classify_seam, crate_prefix, roi_score, SeamCluster};
use crate::index::{spans_overlap_same_file, AnalysisReport, CodeUnitRef};
use crate::lang::SourceLanguage;
use crate::normalize::UnitKind;

/// Canonical JSON schema identifier for [`StorePromotionManifest`].
pub const STORE_PROMOTIONS_SCHEMA_V1: &str = "vein-store-promotions/v1";

/// Recommended action emitted for every valid disjoint-span candidate (`copies >= 2`).
pub const RECOMMENDED_ACTION_PROMOTE_STORE_NODE: &str = "promote_store_node";

/// One source site participating in a store-node promotion candidate.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct StorePromotionSite {
    pub path: String,
    pub unit_name: String,
    pub start_line: usize,
    pub end_line: usize,
}

/// One ranked, disjoint-span store-node promotion candidate derived from a [`SeamCluster`].
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct StorePromotionCandidate {
    pub cluster_id: String,
    pub copies: usize,
    pub distinct_files: usize,
    pub est_removable_lines: usize,
    pub est_removable_non_ws_bytes: usize,
    pub roi: f64,
    pub representative: StorePromotionSite,
    pub members: Vec<StorePromotionSite>,
    pub recommended_action: String,
}

/// Deterministic manifest emitted by `vein --emit-store-promotions`.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct StorePromotionManifest {
    pub schema: String,
    pub language_summary: BTreeMap<String, usize>,
    pub candidate_count: usize,
    pub candidates: Vec<StorePromotionCandidate>,
}

/// Build a deterministic [`StorePromotionManifest`] from `report`, original file `sources`
/// (keyed by `(repo, repo_relative_path)`), and scanned `language_counts`.
///
/// Guarantees:
/// * Every emitted candidate has `copies >= 2` and pairwise disjoint spans within any
///   single `(repo, path)` file (no nested self-containment false positives).
/// * Redundant inner `UnitKind::Block` clusters whose every member is enclosed inside a
///   `Function`, `Method`, or strictly larger `Block` candidate are suppressed.
/// * Candidates are sorted deterministically by `est_removable_non_ws_bytes` desc,
///   `roi` desc, `est_removable_lines` desc, `copies` desc, `cluster_id` asc.
pub fn build_store_promotion_manifest(
    report: &AnalysisReport,
    sources: &BTreeMap<(String, String), String>,
    language_counts: &BTreeMap<SourceLanguage, usize>,
) -> StorePromotionManifest {
    let language_summary: BTreeMap<String, usize> = language_counts
        .iter()
        .map(|(lang, &count)| (lang.to_string(), count))
        .collect();

    let raw_candidates: Vec<RawCandidate<'_>> = report
        .clusters
        .iter()
        .filter_map(|cluster| build_raw_candidate(cluster, sources))
        .collect();

    let mut candidates: Vec<StorePromotionCandidate> = raw_candidates
        .iter()
        .enumerate()
        .filter(|(idx, inner)| !is_subsumed_candidate(*idx, inner, &raw_candidates))
        .map(|(_, raw)| raw.candidate.clone())
        .collect();

    candidates.sort_by(|a, b| {
        b.est_removable_non_ws_bytes
            .cmp(&a.est_removable_non_ws_bytes)
            .then_with(|| b.roi.total_cmp(&a.roi))
            .then_with(|| b.est_removable_lines.cmp(&a.est_removable_lines))
            .then_with(|| b.copies.cmp(&a.copies))
            .then_with(|| a.cluster_id.cmp(&b.cluster_id))
    });

    StorePromotionManifest {
        schema: STORE_PROMOTIONS_SCHEMA_V1.to_owned(),
        language_summary,
        candidate_count: candidates.len(),
        candidates,
    }
}

struct RawCandidate<'a> {
    kind: UnitKind,
    total_lines: usize,
    members: Vec<&'a CodeUnitRef>,
    candidate: StorePromotionCandidate,
}

fn build_raw_candidate<'a>(
    cluster: &'a SeamCluster,
    sources: &BTreeMap<(String, String), String>,
) -> Option<RawCandidate<'a>> {
    let disjoint = select_disjoint_members(&cluster.members);
    if disjoint.len() < 2 {
        return None;
    }

    let copies = disjoint.len();
    let distinct_files = disjoint
        .iter()
        .map(|m| (m.repo.as_str(), m.path.as_str()))
        .collect::<BTreeSet<_>>()
        .len();
    let total_lines: usize = disjoint.iter().map(|m| m.line_count).sum();
    let avg_lines = total_lines / copies;
    let est_removable_lines = (copies - 1) * avg_lines;

    let total_non_ws_bytes: usize = disjoint.iter().map(|m| unit_non_ws_bytes(m, sources)).sum();
    let avg_non_ws_bytes = total_non_ws_bytes / copies;
    let est_removable_non_ws_bytes = (copies - 1) * avg_non_ws_bytes;

    let roi = if copies == cluster.members.len() {
        cluster.roi_score
    } else {
        let owned: Vec<CodeUnitRef> = disjoint.iter().map(|&m| m.clone()).collect();
        let repo_count = owned
            .iter()
            .map(|m| m.repo.as_str())
            .collect::<BTreeSet<_>>()
            .len();
        let crate_count = owned
            .iter()
            .map(|m| (m.repo.as_str(), crate_prefix(&m.path)))
            .collect::<BTreeSet<_>>()
            .len();
        let category = classify_seam(&owned);
        roi_score(
            cluster.exact_kind,
            cluster.avg_jaccard,
            est_removable_lines,
            repo_count,
            crate_count,
        ) * category.roi_multiplier()
    };

    let sites: Vec<StorePromotionSite> = disjoint.iter().map(|m| to_site(m)).collect();
    let representative = sites.first()?.clone();

    Some(RawCandidate {
        kind: cluster.kind,
        total_lines,
        members: disjoint,
        candidate: StorePromotionCandidate {
            cluster_id: cluster.id.clone(),
            copies,
            distinct_files,
            est_removable_lines,
            est_removable_non_ws_bytes,
            roi,
            representative,
            members: sites,
            recommended_action: RECOMMENDED_ACTION_PROMOTE_STORE_NODE.to_owned(),
        },
    })
}

/// Select a deterministic pairwise-disjoint subset of `members` (never keeping two
/// overlapping spans in the same `(repo, path)` file), preferring outer/larger spans.
fn select_disjoint_members(members: &[CodeUnitRef]) -> Vec<&CodeUnitRef> {
    let mut by_span: Vec<&CodeUnitRef> = members.iter().collect();
    by_span.sort_by(|a, b| {
        b.line_count
            .cmp(&a.line_count)
            .then_with(|| canonical_unit_order(a, b))
    });
    let mut kept: Vec<&CodeUnitRef> = Vec::with_capacity(by_span.len());
    for unit in by_span {
        if kept.iter().all(|k| !spans_overlap_same_file(k, unit)) {
            kept.push(unit);
        }
    }
    kept.sort_by(|a, b| canonical_unit_order(a, b));
    kept
}

fn is_subsumed_candidate(idx: usize, inner: &RawCandidate<'_>, all: &[RawCandidate<'_>]) -> bool {
    if inner.kind != UnitKind::Block {
        return false;
    }
    all.iter().enumerate().any(|(o_idx, outer)| {
        if o_idx == idx {
            return false;
        }
        if !matches!(
            outer.kind,
            UnitKind::Function | UnitKind::Method | UnitKind::Block
        ) {
            return false;
        }
        if outer.kind == UnitKind::Block
            && outer.total_lines <= inner.total_lines
            && outer.members.len() <= inner.members.len()
        {
            return false;
        }
        inner.members.iter().all(|im| {
            outer.members.iter().any(|om| {
                om.repo == im.repo
                    && om.path == im.path
                    && om.start_line <= im.start_line
                    && im.end_line <= om.end_line
            })
        })
    })
}

fn to_site(unit: &CodeUnitRef) -> StorePromotionSite {
    let path = if unit.repo.is_empty() {
        unit.path.clone()
    } else {
        format!("{}/{}", unit.repo, unit.path)
    };
    StorePromotionSite {
        path,
        unit_name: unit.symbol.clone(),
        start_line: unit.start_line,
        end_line: unit.end_line,
    }
}

fn unit_non_ws_bytes(unit: &CodeUnitRef, sources: &BTreeMap<(String, String), String>) -> usize {
    if let Some(src) = sources.get(&(unit.repo.clone(), unit.path.clone())) {
        span_non_ws_bytes(src, unit.start_line, unit.end_line)
    } else {
        unit.token_count.saturating_mul(4)
    }
}

/// Count UTF-8 non-whitespace bytes across 1-based inclusive lines `[start_line..=end_line]`.
pub fn span_non_ws_bytes(source: &str, start_line: usize, end_line: usize) -> usize {
    if start_line == 0 || end_line < start_line {
        return 0;
    }
    source
        .lines()
        .skip(start_line - 1)
        .take(end_line - start_line + 1)
        .map(|line| {
            line.chars()
                .filter(|c| !c.is_whitespace())
                .map(char::len_utf8)
                .sum::<usize>()
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::{AnalysisConfig, BlockDetectionPolicy, CrossRepoPolicy};
    use crate::Analyzer;

    #[test]
    fn nssa_multi_file_disjoint_blocks_produce_ranked_manifest_with_zero_nested_overlaps() {
        let kernel_a = r#"
@pre writable_slice %dst %len
fn kernel_alpha(%dst: buf.u8, %src: buf.u8, %len: i64, %flag: i64) -> i64 {
  %c0: i64 = const 0
  %c1: i64 = const 1
  if %flag {
    for %i in %c0..%len {
      %v: u8 = buf.load.u8 %src, %i
      %m: u8 = u8.xor %v, 165
      %s: u8 = u8.add %m, 7
      buf.store.u8 %dst, %i, %s
    }
  }
  %out: i64 = i64.add %len, %c1
  ret %out
}
"#;
        let kernel_b = r#"
@pre writable_slice %out_buf %count
fn kernel_beta(%out_buf: buf.u8, %in_buf: buf.u8, %count: i64, %mode: i64) -> i64 {
  %zero: i64 = const 0
  %two: i64 = const 2
  %extra: i64 = i64.mul %count, %two
  if %mode {
    for %idx in %zero..%count {
      %b: u8 = buf.load.u8 %in_buf, %idx
      %x: u8 = u8.xor %b, 165
      %y: u8 = u8.add %x, 7
      buf.store.u8 %out_buf, %idx, %y
    }
  }
  %res: i64 = i64.sub %extra, %count
  ret %res
}
"#;
        let cfg = AnalysisConfig {
            min_fn_tokens: 45,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            block_detection: BlockDetectionPolicy::Enabled {
                min_block_tokens: 12,
            },
            ..AnalysisConfig::default()
        };
        let mut analyzer = Analyzer::new(cfg);
        analyzer.ingest_source_for_language(
            SourceLanguage::Nssa,
            "kernels",
            "alpha.nssa",
            kernel_a,
        );
        analyzer.ingest_source_for_language(SourceLanguage::Nssa, "kernels", "beta.nssa", kernel_b);
        let report = analyzer.finish();

        // Confirm zero nested same-file overlaps in matches or clusters.
        for m in &report.matches {
            assert!(
                !spans_overlap_same_file(&m.left, &m.right),
                "unexpected same-file overlap: {:?} <-> {:?}",
                m.left,
                m.right
            );
        }

        let mut sources = BTreeMap::new();
        sources.insert(
            ("kernels".to_owned(), "alpha.nssa".to_owned()),
            kernel_a.to_owned(),
        );
        sources.insert(
            ("kernels".to_owned(), "beta.nssa".to_owned()),
            kernel_b.to_owned(),
        );
        let mut langs = BTreeMap::new();
        langs.insert(SourceLanguage::Nssa, 2);

        let manifest = build_store_promotion_manifest(&report, &sources, &langs);
        assert_eq!(manifest.schema, STORE_PROMOTIONS_SCHEMA_V1);
        assert_eq!(manifest.language_summary.get("nssa"), Some(&2));
        assert_eq!(manifest.candidate_count, manifest.candidates.len());
        assert!(
            manifest.candidate_count >= 1,
            "expected at least one disjoint cross-file .nssa block candidate, got {manifest:?}"
        );

        let top = &manifest.candidates[0];
        assert_eq!(top.copies, 2);
        assert_eq!(top.distinct_files, 2);
        assert_eq!(
            top.recommended_action,
            RECOMMENDED_ACTION_PROMOTE_STORE_NODE
        );
        assert!(top.est_removable_non_ws_bytes > 0);
        assert!(top.est_removable_lines > 0);
        assert!(top.roi > 0.0);
        assert_eq!(top.representative, top.members[0]);

        // Verify deterministic ordering and pairwise disjointness across every candidate.
        for cand in &manifest.candidates {
            assert!(cand.copies >= 2);
            for (i, a) in cand.members.iter().enumerate() {
                for b in &cand.members[i + 1..] {
                    assert!(
                        !(a.path == b.path
                            && a.start_line <= b.end_line
                            && b.start_line <= a.end_line),
                        "overlapping members in candidate {}: {:?} vs {:?}",
                        cand.cluster_id,
                        a,
                        b
                    );
                }
            }
        }
    }

    #[test]
    fn manifest_defensively_drops_overlapping_members_and_subsumed_inner_block_clusters() {
        use crate::cluster::SeamCategory;
        use crate::index::{ExactMatchKind, SourceRole, REPORT_SCHEMA_VERSION};
        use crate::normalize::Visibility;

        let mk_unit = |path: &str, kind: UnitKind, sym: &str, s: usize, e: usize| CodeUnitRef {
            repo: "r".to_owned(),
            path: path.to_owned(),
            kind,
            symbol: sym.to_owned(),
            start_line: s,
            end_line: e,
            line_count: e - s + 1,
            token_count: (e - s + 1) * 5,
            blake3: "h".to_owned(),
            strict_blake3: "h".to_owned(),
            literal_blake3: "h".to_owned(),
            is_test: false,
            role: SourceRole::FirstParty,
            visibility: Visibility::Public,
            package_name: None,
        };

        // Cluster 1: nested-only same-file cluster (legacy report) -> must be dropped completely.
        let nested_only = SeamCluster {
            id: "nested0000000001".to_owned(),
            kind: UnitKind::Block,
            exact_kind: ExactMatchKind::NearClone,
            member_count: 2,
            repo_count: 1,
            crate_count: 1,
            avg_lines: 39,
            duplicated_lines: 39,
            min_jaccard: 0.95,
            avg_jaccard: 0.95,
            roi_score: 50.0,
            members: vec![
                mk_unit("a.nssa", UnitKind::Block, "f#if@L10-L50", 10, 50),
                mk_unit("a.nssa", UnitKind::Block, "f#if@L12-L48", 12, 48),
            ],
            category: SeamCategory::Logic,
        };

        // Cluster 2: outer function across a.nssa & b.nssa.
        let outer_fn = SeamCluster {
            id: "outer00000000002".to_owned(),
            kind: UnitKind::Function,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
            member_count: 2,
            repo_count: 1,
            crate_count: 1,
            avg_lines: 40,
            duplicated_lines: 40,
            min_jaccard: 1.0,
            avg_jaccard: 1.0,
            roi_score: 60.0,
            members: vec![
                mk_unit("a.nssa", UnitKind::Function, "foo", 1, 40),
                mk_unit("b.nssa", UnitKind::Function, "bar", 1, 40),
            ],
            category: SeamCategory::Logic,
        };

        // Cluster 3: inner block strictly enclosed inside outer_fn (same 2 files) -> subsumed.
        let inner_subsumed = SeamCluster {
            id: "inner00000000003".to_owned(),
            kind: UnitKind::Block,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
            member_count: 2,
            repo_count: 1,
            crate_count: 1,
            avg_lines: 20,
            duplicated_lines: 20,
            min_jaccard: 1.0,
            avg_jaccard: 1.0,
            roi_score: 30.0,
            members: vec![
                mk_unit("a.nssa", UnitKind::Block, "foo#for@L10-L29", 10, 29),
                mk_unit("b.nssa", UnitKind::Block, "bar#for@L10-L29", 10, 29),
            ],
            category: SeamCategory::Logic,
        };

        // Cluster 4: inner block appearing in a 3rd file c.nssa too -> NOT subsumed, must survive!
        let inner_wider = SeamCluster {
            id: "wider00000000004".to_owned(),
            kind: UnitKind::Block,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
            member_count: 3,
            repo_count: 1,
            crate_count: 1,
            avg_lines: 15,
            duplicated_lines: 30,
            min_jaccard: 1.0,
            avg_jaccard: 1.0,
            roi_score: 45.0,
            members: vec![
                mk_unit("a.nssa", UnitKind::Block, "foo#if@L15-L29", 15, 29),
                mk_unit("b.nssa", UnitKind::Block, "bar#if@L15-L29", 15, 29),
                mk_unit("c.nssa", UnitKind::Block, "baz#if@L5-L19", 5, 19),
            ],
            category: SeamCategory::Logic,
        };

        let report = AnalysisReport {
            schema_version: REPORT_SCHEMA_VERSION,
            files_indexed: 3,
            files_skipped_parse_error: 0,
            units_indexed: 9,
            matches: Vec::new(),
            repeated_types: Vec::new(),
            clusters: vec![nested_only, outer_fn, inner_subsumed, inner_wider],
            structural_type_clusters: Vec::new(),
        };

        let manifest = build_store_promotion_manifest(&report, &BTreeMap::new(), &BTreeMap::new());
        let ids: Vec<&str> = manifest
            .candidates
            .iter()
            .map(|c| c.cluster_id.as_str())
            .collect();
        assert_eq!(ids, vec!["outer00000000002", "wider00000000004"]);
        assert_eq!(manifest.candidate_count, 2);
    }
}
