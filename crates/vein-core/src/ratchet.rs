//! Baseline snapshots and the CI duplication ratchet.
//!
//! A [`BaselineSnapshot`] records the duplication present when the baseline was taken,
//! keyed by content-addressed identities that survive line shifts and report
//! reordering. [`diff_against_baseline`] then reports only *new* or *regressed*
//! duplication, so CI can fail on growth without blocking on existing debt.
//!
//! Identities:
//!
//! * **Match fingerprint** ([`match_fingerprint`]): the exact-identity tag plus the
//!   sorted pair of `(repo, path, symbol, strict_blake3, literal_blake3)` sides. Line
//!   numbers are excluded, so moving code within a file does not create a "new" seam;
//!   editing either side (changing its hash) does.
//! * **Cluster canonical hash** ([`cluster_canonical_hash`]): the cluster's unit kind
//!   plus the smallest member hash of the kind the cluster is exact on (`strict_blake3`
//!   for exact-AST and near-clone clusters, `literal_blake3` for literal-parameterized
//!   ones), formatted as `<kind>:<hash>`. When a cluster's canonical hash moves (a new
//!   member sorts first, or its exact kind weakens), the diff falls back to any
//!   kind-qualified member hash that names an otherwise-unclaimed baseline cluster, so
//!   growth is reported as growth rather than as a new cluster while claiming each
//!   baseline cluster at most once.
//! * **Type cluster key**: `shape_blake3`.
//!
//! `report.matches` is capped by `max_matches`; seams beyond the cap are invisible to
//! both the snapshot and the diff.

use std::collections::{BTreeMap, BTreeSet};

use crate::cluster::{SeamCluster, StructuralTypeCluster};
use crate::config::RatchetPolicy;
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind};
use crate::normalize::UnitKind;

/// Current [`BaselineSnapshot`] JSON schema version.
pub const BASELINE_SCHEMA_VERSION: u32 = 1;

/// Diagnostic code for a non-comment, non-`#[doc = ...]` code line exceeding
/// [`RatchetPolicy::max_code_line_length`].
pub const E_VEIN_LINE_PACKING: &str = "E_VEIN_LINE_PACKING";

/// Diagnostic code for multiple top-level item declarations packed onto one code line,
/// exceeding [`RatchetPolicy::max_items_per_line`].
pub const E_VEIN_MULTI_ITEM_LINE: &str = "E_VEIN_MULTI_ITEM_LINE";

/// Diagnostic code for total non-whitespace code bytes exceeding
/// [`RatchetPolicy::max_non_ws_bytes`].
pub const E_VEIN_NON_WS_BYTES_CEILING: &str = "E_VEIN_NON_WS_BYTES_CEILING";

/// Machine-readable diagnostic code for a line-integrity or byte-ceiling violation.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub enum LineIntegrityViolationCode {
    #[serde(rename = "E_VEIN_LINE_PACKING")]
    LinePacking,
    #[serde(rename = "E_VEIN_MULTI_ITEM_LINE")]
    MultiItemLine,
    #[serde(rename = "E_VEIN_NON_WS_BYTES_CEILING")]
    NonWsBytesCeiling,
}

impl LineIntegrityViolationCode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::LinePacking => E_VEIN_LINE_PACKING,
            Self::MultiItemLine => E_VEIN_MULTI_ITEM_LINE,
            Self::NonWsBytesCeiling => E_VEIN_NON_WS_BYTES_CEILING,
        }
    }
}

impl std::fmt::Display for LineIntegrityViolationCode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One deterministic anti-line-packing or non-whitespace byte ceiling violation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct LineIntegrityViolation {
    pub code: LineIntegrityViolationCode,
    pub repo: String,
    pub path: String,
    /// 1-based line number (`0` for corpus-wide ceilings such as `E_VEIN_NON_WS_BYTES_CEILING`).
    pub line: usize,
    pub observed: usize,
    pub limit: usize,
    pub detail: String,
}

impl LineIntegrityViolation {
    /// Human-readable location (`repo/path:line` for per-line violations, `corpus` for aggregate).
    pub fn location(&self) -> String {
        if self.repo.is_empty() && self.path.is_empty() {
            "corpus".to_owned()
        } else if self.line == 0 {
            format!("{}/{}", self.repo, self.path)
        } else {
            format!("{}/{}:{}", self.repo, self.path, self.line)
        }
    }
}

/// Deterministic line-integrity and non-whitespace byte report over scanned sources.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LineIntegrityReport {
    /// Total non-whitespace code bytes across all scanned non-generated files (comments and
    /// `#[doc ...]` attributes excluded, invariant to whitespace/minification).
    pub non_ws_bytes: usize,
    /// Maximum character length observed on any non-comment, non-`#[doc ...]` code line.
    pub max_code_line_length_observed: usize,
    /// Number of non-generated files included in line-integrity accounting.
    pub files_scanned: usize,
    /// Deterministic, sorted list of violations.
    pub violations: Vec<LineIntegrityViolation>,
    /// `true` iff `violations.is_empty()`.
    pub passed: bool,
    /// Concise human-readable summary.
    pub summary: String,
}

impl Default for LineIntegrityReport {
    fn default() -> Self {
        Self {
            non_ws_bytes: 0,
            max_code_line_length_observed: 0,
            files_scanned: 0,
            violations: Vec::new(),
            passed: true,
            summary: "line integrity passed: 0 file(s), 0 non-ws byte(s), max code line 0 char(s), 0 violation(s)".to_owned(),
        }
    }
}

/// Order-independent record of the duplication in one [`AnalysisReport`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineSnapshot {
    pub schema_version: u32,
    /// [`match_fingerprint`] of every reported match.
    pub match_fingerprints: BTreeSet<String>,
    /// [`cluster_canonical_hash`] -> member count (max over clusters sharing a hash).
    pub cluster_member_counts: BTreeMap<String, usize>,
    /// `shape_blake3` -> member count (max over clusters sharing a shape).
    pub type_cluster_member_counts: BTreeMap<String, usize>,
    /// `strict_blake3` (legacy `blake3` when empty) of every matched or clustered unit.
    pub unit_hashes: BTreeSet<String>,
}

/// A baseline seam cluster that gained members.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ClusterGrowth {
    pub canonical_hash: String,
    /// `repo/path::symbol` of the cluster's first member in canonical order.
    pub representative: String,
    pub baseline_members: usize,
    pub current_members: usize,
}

/// Duplication introduced or resolved relative to a baseline, with the CI verdict.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct RatchetDiff {
    pub new_matches: Vec<CloneMatch>,
    pub resolved_match_count: usize,
    pub new_clusters: Vec<SeamCluster>,
    pub grown_clusters: Vec<ClusterGrowth>,
    #[serde(default)]
    pub shrunk_cluster_count: usize,
    pub resolved_cluster_count: usize,
    pub new_type_clusters: Vec<StructuralTypeCluster>,
    pub resolved_type_cluster_count: usize,
    #[serde(default)]
    pub unclaimed_headroom: bool,
    pub passed: bool,
    pub summary: String,
}

/// Single highest-leverage duplication cluster nominated for the next subtractive pass.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NextSubtractionTarget {
    pub cluster_id: String,
    pub canonical_hash: String,
    pub representative: String,
    pub member_count: usize,
    pub repo_count: usize,
    pub estimated_removable_lines: usize,
}

/// Concise subtractive-hardening scorecard emitted by `--scorecard` / `--next-target`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SubtractiveScorecard {
    pub total_matches: usize,
    pub total_clusters: usize,
    pub total_type_clusters: usize,
    pub resolved_matches: usize,
    pub resolved_clusters: usize,
    pub shrunk_clusters: usize,
    pub resolved_type_clusters: usize,
    pub unclaimed_headroom: bool,
    pub ratchet_passed: Option<bool>,
    #[serde(default)]
    pub non_ws_bytes: usize,
    #[serde(default)]
    pub max_code_line_length_observed: usize,
    #[serde(default)]
    pub line_packing_violations: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub line_integrity_violations: Vec<LineIntegrityViolation>,
    pub next_target: Option<NextSubtractionTarget>,
}

impl BaselineSnapshot {
    /// Snapshot `report`. The result depends only on the report's content, not on the
    /// order of its matches, clusters, or members.
    pub fn from_report(report: &AnalysisReport) -> Self {
        let mut unit_hashes = BTreeSet::new();
        let match_fingerprints = report
            .matches
            .iter()
            .map(|m| {
                unit_hashes.insert(unit_hash(&m.left).to_owned());
                unit_hashes.insert(unit_hash(&m.right).to_owned());
                match_fingerprint(m)
            })
            .collect();

        let mut cluster_member_counts: BTreeMap<String, usize> = BTreeMap::new();
        for cluster in &report.clusters {
            unit_hashes.extend(cluster.members.iter().map(|u| unit_hash(u).to_owned()));
            max_insert(
                &mut cluster_member_counts,
                cluster_canonical_hash(cluster),
                cluster.member_count,
            );
        }

        let mut type_cluster_member_counts: BTreeMap<String, usize> = BTreeMap::new();
        for cluster in &report.structural_type_clusters {
            max_insert(
                &mut type_cluster_member_counts,
                cluster.shape_blake3.clone(),
                cluster.member_count,
            );
        }

        unit_hashes.remove("");
        Self {
            schema_version: BASELINE_SCHEMA_VERSION,
            match_fingerprints,
            cluster_member_counts,
            type_cluster_member_counts,
            unit_hashes,
        }
    }

    /// Parse a snapshot, rejecting any `schema_version` other than
    /// [`BASELINE_SCHEMA_VERSION`].
    pub fn from_json(input: &str) -> Result<Self, String> {
        let value: serde_json::Value =
            serde_json::from_str(input).map_err(|e| format!("invalid baseline JSON: {e}"))?;
        let version = value
            .get("schema_version")
            .ok_or_else(|| "invalid baseline: missing `schema_version`".to_owned())?;
        if version.as_u64() != Some(u64::from(BASELINE_SCHEMA_VERSION)) {
            return Err(format!(
                "unsupported baseline schema_version {version} (expected {BASELINE_SCHEMA_VERSION})"
            ));
        }
        serde_json::from_value(value).map_err(|e| format!("invalid baseline: {e}"))
    }

    /// Deterministic pretty JSON (all collections are ordered).
    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self).map_err(|e| format!("failed to serialize baseline: {e}"))
    }
}

/// Keep the larger count when several clusters share a key.
fn max_insert(map: &mut BTreeMap<String, usize>, key: String, count: usize) {
    let entry = map.entry(key).or_insert(count);
    *entry = (*entry).max(count);
}

/// Strict structural hash of a unit, falling back to the legacy `blake3`.
fn unit_hash(unit: &CodeUnitRef) -> &str {
    if unit.strict_blake3.is_empty() {
        &unit.blake3
    } else {
        &unit.strict_blake3
    }
}

/// Literal-parameterized hash of a unit, falling back to the legacy `blake3`.
fn unit_literal_hash(unit: &CodeUnitRef) -> &str {
    if unit.literal_blake3.is_empty() {
        &unit.blake3
    } else {
        &unit.literal_blake3
    }
}

fn exact_kind_tag(kind: ExactMatchKind) -> &'static str {
    crate::vein_shared::exact_kind_str(kind)
}

/// Order-independent identity of a match: its exact tag plus the sorted pair of
/// `(repo, path, symbol, strict_blake3, literal_blake3)` sides, encoded as a JSON array
/// so no field value can collide with a separator.
pub fn match_fingerprint(m: &CloneMatch) -> String {
    let side = |u: &CodeUnitRef| {
        [
            u.repo.clone(),
            u.path.clone(),
            u.symbol.clone(),
            unit_hash(u).to_owned(),
            unit_literal_hash(u).to_owned(),
        ]
    };
    let (a, b) = (side(&m.left), side(&m.right));
    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
    serde_json::json!([exact_kind_tag(m.exact_ast_match), lo, hi]).to_string()
}

/// The hashes a cluster member contributes for the cluster's exact kind.
fn cluster_member_hash(kind: ExactMatchKind, unit: &CodeUnitRef) -> &str {
    match kind {
        ExactMatchKind::LiteralParameterized => unit_literal_hash(unit),
        ExactMatchKind::ExactNormalizedAst | ExactMatchKind::NearClone => unit_hash(unit),
    }
}

fn unit_kind_tag(kind: UnitKind) -> &'static str {
    crate::vein_shared::unit_kind_label(kind)
}

fn kind_qualified_key(kind: UnitKind, hash: &str) -> String {
    format!("{}:{hash}", unit_kind_tag(kind))
}

/// Stable identity of a seam cluster that survives member order and line shifts: the
/// cluster's unit kind plus the smallest member hash of the kind the cluster is exact on.
pub fn cluster_canonical_hash(cluster: &SeamCluster) -> String {
    let hash = cluster
        .members
        .iter()
        .map(|u| cluster_member_hash(cluster.exact_kind, u))
        .filter(|h| !h.is_empty())
        .min()
        .unwrap_or(cluster.id.as_str());
    kind_qualified_key(cluster.kind, hash)
}

fn representative(cluster: &SeamCluster) -> String {
    cluster.members.first().map_or_else(String::new, |m| {
        format!("{}/{}::{}", m.repo, m.path, m.symbol)
    })
}

/// Compare `current` against `baseline` and apply `policy`.
///
/// Output lists are sorted by identity (fingerprint, canonical hash, shape hash), so the
/// diff is deterministic for a given baseline and report content.
pub fn diff_against_baseline(
    baseline: &BaselineSnapshot,
    current: &AnalysisReport,
    policy: &RatchetPolicy,
) -> RatchetDiff {
    // Matches.
    let mut keyed_matches: Vec<(String, &CloneMatch)> = current
        .matches
        .iter()
        .map(|m| (match_fingerprint(m), m))
        .collect();
    keyed_matches.sort_by(|(fa, a), (fb, b)| {
        fa.cmp(fb)
            .then_with(|| a.left.start_line.cmp(&b.left.start_line))
            .then_with(|| a.right.start_line.cmp(&b.right.start_line))
            .then_with(|| a.left.end_line.cmp(&b.left.end_line))
            .then_with(|| a.right.end_line.cmp(&b.right.end_line))
    });
    let current_fingerprints: BTreeSet<&str> =
        keyed_matches.iter().map(|(fp, _)| fp.as_str()).collect();
    let resolved_match_count = baseline
        .match_fingerprints
        .iter()
        .filter(|fp| !current_fingerprints.contains(fp.as_str()))
        .count();
    let new_matches: Vec<CloneMatch> = keyed_matches
        .iter()
        .filter(|(fp, _)| !baseline.match_fingerprints.contains(fp))
        .map(|(_, m)| (*m).clone())
        .collect();

    // Seam clusters: exact canonical-hash matches first, then kind-qualified member-hash
    // fallback against baseline clusters nothing claimed yet (strictly 1-to-1).
    let mut keyed_clusters: Vec<(String, &SeamCluster)> = current
        .clusters
        .iter()
        .map(|c| (cluster_canonical_hash(c), c))
        .collect();
    keyed_clusters.sort_by(|(ka, a), (kb, b)| ka.cmp(kb).then_with(|| a.id.cmp(&b.id)));
    let mut matched_keys: BTreeSet<&str> = BTreeSet::new();
    let mut claimed: Vec<Option<(&String, usize)>> = vec![None; keyed_clusters.len()];
    for (idx, (key, _)) in keyed_clusters.iter().enumerate() {
        if let Some((bk, &baseline_members)) = baseline.cluster_member_counts.get_key_value(key)
            && matched_keys.insert(bk.as_str())
        {
            claimed[idx] = Some((bk, baseline_members));
        }
    }
    for (idx, (_, cluster)) in keyed_clusters.iter().enumerate() {
        if claimed[idx].is_some() {
            continue;
        }
        let candidates: BTreeSet<String> = cluster
            .members
            .iter()
            .flat_map(|u| [unit_hash(u), unit_literal_hash(u)])
            .filter(|h| !h.is_empty())
            .map(|h| kind_qualified_key(cluster.kind, h))
            .collect();
        if let Some((bk, &baseline_members)) = candidates.iter().find_map(|candidate| {
            baseline
                .cluster_member_counts
                .get_key_value(candidate)
                .filter(|(k, _)| !matched_keys.contains(k.as_str()))
        }) {
            matched_keys.insert(bk.as_str());
            claimed[idx] = Some((bk, baseline_members));
        }
    }
    let mut new_clusters = Vec::new();
    let mut grown_clusters = Vec::new();
    let mut shrunk_cluster_count = 0usize;
    for ((_, cluster), hit) in keyed_clusters.into_iter().zip(claimed) {
        match hit {
            Some((k, baseline_members)) => {
                if cluster.member_count > baseline_members {
                    grown_clusters.push(ClusterGrowth {
                        canonical_hash: k.clone(),
                        representative: representative(cluster),
                        baseline_members,
                        current_members: cluster.member_count,
                    });
                } else if cluster.member_count < baseline_members {
                    shrunk_cluster_count += 1;
                }
            }
            None => new_clusters.push(cluster.clone()),
        }
    }
    let resolved_cluster_count = baseline
        .cluster_member_counts
        .keys()
        .filter(|k| !matched_keys.contains(k.as_str()))
        .count();

    // Structural type clusters.
    let mut sorted_types: Vec<&StructuralTypeCluster> =
        current.structural_type_clusters.iter().collect();
    sorted_types.sort_by(|a, b| {
        a.shape_blake3
            .cmp(&b.shape_blake3)
            .then_with(|| b.member_count.cmp(&a.member_count))
    });
    let current_shapes: BTreeSet<&str> = sorted_types
        .iter()
        .map(|c| c.shape_blake3.as_str())
        .collect();
    let new_type_clusters: Vec<StructuralTypeCluster> = sorted_types
        .into_iter()
        .filter(|c| {
            !baseline
                .type_cluster_member_counts
                .contains_key(&c.shape_blake3)
        })
        .cloned()
        .collect();
    let resolved_type_cluster_count = baseline
        .type_cluster_member_counts
        .keys()
        .filter(|k| !current_shapes.contains(k.as_str()))
        .count();

    let unclaimed_headroom = resolved_match_count > 0
        || resolved_cluster_count > 0
        || shrunk_cluster_count > 0
        || resolved_type_cluster_count > 0;
    let passed = new_matches.len() <= policy.max_new_seams
        && new_clusters.len() <= policy.max_new_clusters
        && (!policy.fail_on_cluster_growth || grown_clusters.is_empty())
        && new_type_clusters.len() <= policy.max_new_type_clusters
        && (!policy.fail_on_unclaimed_headroom || !unclaimed_headroom);
    let headroom_note = if policy.fail_on_unclaimed_headroom && unclaimed_headroom {
        "; UNCLAIMED HEADROOM (tighten baseline with --save-baseline)"
    } else {
        ""
    };
    let summary = format!(
        "ratchet {}: {} new seam(s) (budget {}), {} new cluster(s) (budget {}), {} grown cluster(s) ({}), {} new type cluster(s) (budget {}); resolved {} seam(s), {} cluster(s) ({} shrunk), {} type cluster(s){}",
        if passed { "passed" } else { "FAILED" },
        new_matches.len(),
        policy.max_new_seams,
        new_clusters.len(),
        policy.max_new_clusters,
        grown_clusters.len(),
        if policy.fail_on_cluster_growth {
            "growth fails"
        } else {
            "growth allowed"
        },
        new_type_clusters.len(),
        policy.max_new_type_clusters,
        resolved_match_count,
        resolved_cluster_count,
        shrunk_cluster_count,
        resolved_type_cluster_count,
        headroom_note,
    );

    RatchetDiff {
        new_matches,
        resolved_match_count,
        new_clusters,
        grown_clusters,
        shrunk_cluster_count,
        resolved_cluster_count,
        new_type_clusters,
        resolved_type_cluster_count,
        unclaimed_headroom,
        passed,
        summary,
    }
}

/// Verify that `next` baseline snapshot is strictly monotone non-loosening relative to `previous`.
///
/// Rejects any newly added match fingerprint, newly added seam or type cluster, or increased
/// cluster member count so a baseline update in git history can only tighten.
pub fn check_baseline_monotonic(
    previous: &BaselineSnapshot,
    next: &BaselineSnapshot,
) -> Result<(), Vec<String>> {
    let mut errors = Vec::new();
    for fp in &next.match_fingerprints {
        if !previous.match_fingerprints.contains(fp) {
            errors.push(format!(
                "baseline loosened: new match fingerprint added ({fp})"
            ));
        }
    }
    for (key, &next_count) in &next.cluster_member_counts {
        match previous.cluster_member_counts.get(key) {
            None => errors.push(format!(
                "baseline loosened: new cluster `{key}` added (members={next_count})"
            )),
            Some(&prev_count) if next_count > prev_count => errors.push(format!(
                "baseline loosened: cluster `{key}` grew ({prev_count} -> {next_count})"
            )),
            _ => {}
        }
    }
    for (shape, &next_count) in &next.type_cluster_member_counts {
        match previous.type_cluster_member_counts.get(shape) {
            None => errors.push(format!(
                "baseline loosened: new type cluster `{shape}` added (members={next_count})"
            )),
            Some(&prev_count) if next_count > prev_count => errors.push(format!(
                "baseline loosened: type cluster `{shape}` grew ({prev_count} -> {next_count})"
            )),
            _ => {}
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Deterministic, string/comment/doc-aware line-integrity and non-whitespace byte scanner.
///
/// Ignores `//`, `///`, `//!`, nested `/* ... */` block comments, string/raw-string/char literal
/// interiors, and `#[doc ...]` / `#![doc ...]` attributes so legitimate docstrings and
/// single-line `compile_fail` doctests are never falsely flagged, while catching:
/// - `E_VEIN_LINE_PACKING`: non-comment, non-doc code lines exceeding `max_code_line_length`,
/// - `E_VEIN_MULTI_ITEM_LINE`: multiple item declarations packed onto a single code line,
/// - `E_VEIN_NON_WS_BYTES_CEILING`: total non-whitespace code bytes exceeding `max_non_ws_bytes`.
pub struct LineIntegrityScanner<'a> {
    policy: &'a RatchetPolicy,
    non_ws_bytes: usize,
    max_code_line_length_observed: usize,
    files_scanned: usize,
    violations: Vec<LineIntegrityViolation>,
}

#[derive(Debug)]
struct FileLexState {
    block_comment_depth: usize,
    in_string: bool,
    in_raw_string: Option<usize>,
    doc_attr_depth: usize,
    bracket_depth: usize,
    restore_item_start_at_bracket: Option<usize>,
    paren_depth: usize,
    restore_item_start_at_paren: Option<usize>,
    at_item_start: bool,
    expect_vis_parens: bool,
    expect_extern_abi: bool,
    prev_was_continuation: bool,
}

impl Default for FileLexState {
    fn default() -> Self {
        Self {
            block_comment_depth: 0,
            in_string: false,
            in_raw_string: None,
            doc_attr_depth: 0,
            bracket_depth: 0,
            restore_item_start_at_bracket: None,
            paren_depth: 0,
            restore_item_start_at_paren: None,
            at_item_start: true,
            expect_vis_parens: false,
            expect_extern_abi: false,
            prev_was_continuation: false,
        }
    }
}

fn is_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

fn match_doc_attr_open(chars: &[char], i: usize) -> Option<usize> {
    if chars.get(i) != Some(&'#') {
        return None;
    }
    let mut j = i + 1;
    if chars.get(j) == Some(&'!') {
        j += 1;
    }
    while matches!(chars.get(j), Some(' ' | '\t')) {
        j += 1;
    }
    if chars.get(j) != Some(&'[') {
        return None;
    }
    j += 1;
    let after_open = j;
    while matches!(chars.get(j), Some(' ' | '\t')) {
        j += 1;
    }
    if chars.get(j..j + 3) != Some(&['d', 'o', 'c']) {
        return None;
    }
    if chars.get(j + 3).is_some_and(|&c| is_ident_continue(c)) {
        return None;
    }
    Some(after_open)
}

fn match_raw_string_open(chars: &[char], i: usize) -> Option<(usize, usize)> {
    let mut j = i;
    if matches!(chars.get(j), Some('b' | 'c')) {
        j += 1;
    }
    if chars.get(j) != Some(&'r') {
        return None;
    }
    j += 1;
    let mut hashes = 0usize;
    while chars.get(j) == Some(&'#') {
        hashes += 1;
        j += 1;
    }
    if chars.get(j) != Some(&'"') {
        return None;
    }
    j += 1;
    Some((j - i, hashes))
}

fn match_string_open(chars: &[char], i: usize) -> Option<usize> {
    if chars.get(i) == Some(&'"') {
        Some(1)
    } else if matches!(chars.get(i), Some('b' | 'c')) && chars.get(i + 1) == Some(&'"') {
        Some(2)
    } else {
        None
    }
}

fn match_char_literal(chars: &[char], i: usize) -> Option<usize> {
    let prefix = if chars.get(i) == Some(&'\'') {
        1
    } else if chars.get(i) == Some(&'b') && chars.get(i + 1) == Some(&'\'') {
        2
    } else {
        return None;
    };
    let j = i + prefix;
    let &ch = chars.get(j)?;
    if ch == '\\' {
        let &esc = chars.get(j + 1)?;
        if esc == 'u' && chars.get(j + 2) == Some(&'{') {
            let limit = chars.len().min(j + 11);
            for (k, &c) in chars.iter().enumerate().take(limit).skip(j + 3) {
                if c == '}' && chars.get(k + 1) == Some(&'\'') {
                    return Some((k + 2) - i);
                }
                if !c.is_ascii_hexdigit() && c != '_' {
                    return None;
                }
            }
            return None;
        }
        if esc == 'x' {
            if chars.get(j + 2).is_some_and(|c| c.is_ascii_hexdigit())
                && chars.get(j + 3).is_some_and(|c| c.is_ascii_hexdigit())
                && chars.get(j + 4) == Some(&'\'')
            {
                return Some((j + 5) - i);
            }
            return None;
        }
        if chars.get(j + 2) == Some(&'\'') {
            return Some((j + 3) - i);
        }
        return None;
    }
    if ch != '\'' && chars.get(j + 1) == Some(&'\'') {
        return Some((j + 2) - i);
    }
    None
}

fn next_non_ws_char(chars: &[char], from: usize) -> Option<char> {
    chars[from..].iter().copied().find(|c| !c.is_whitespace())
}

impl<'a> LineIntegrityScanner<'a> {
    /// Start an incremental line-integrity scan under `policy`.
    pub fn new(policy: &'a RatchetPolicy) -> Self {
        Self {
            policy,
            non_ws_bytes: 0,
            max_code_line_length_observed: 0,
            files_scanned: 0,
            violations: Vec::new(),
        }
    }

    /// Scan one source file `(repo, path, source)`. Generated sources are skipped.
    pub fn scan_source(&mut self, repo: &str, path: &str, source: &str) {
        if crate::is_generated_source(source) {
            return;
        }
        self.files_scanned += 1;
        let mut st = FileLexState::default();
        let mut line_code_buf = String::new();

        for (idx, line) in source.lines().enumerate() {
            let line_no = idx + 1;
            let chars: Vec<char> = line.chars().collect();
            line_code_buf.clear();
            let mut has_non_ws_code = false;
            let mut items_on_line = 0usize;

            if st.block_comment_depth == 0
                && !st.in_string
                && st.in_raw_string.is_none()
                && st.doc_attr_depth == 0
                && st.paren_depth == 0
                && st.bracket_depth == 0
                && !st.prev_was_continuation
                && !st.expect_vis_parens
                && !st.expect_extern_abi
            {
                st.at_item_start = true;
            }

            let mut i = 0usize;
            while i < chars.len() {
                if st.block_comment_depth > 0 {
                    if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
                        st.block_comment_depth += 1;
                        i += 2;
                    } else if chars[i] == '*' && chars.get(i + 1) == Some(&'/') {
                        st.block_comment_depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                    continue;
                }

                if st.in_string {
                    if chars[i] == '\\' {
                        let step = if i + 1 < chars.len() { 2 } else { 1 };
                        if st.doc_attr_depth == 0 {
                            for &c in &chars[i..i + step] {
                                if !c.is_whitespace() {
                                    self.non_ws_bytes += c.len_utf8();
                                }
                            }
                        }
                        i += step;
                    } else if chars[i] == '"' {
                        st.in_string = false;
                        if st.doc_attr_depth == 0 {
                            self.non_ws_bytes += 1;
                            line_code_buf.push('"');
                            has_non_ws_code = true;
                        }
                        i += 1;
                    } else {
                        if st.doc_attr_depth == 0 && !chars[i].is_whitespace() {
                            self.non_ws_bytes += chars[i].len_utf8();
                        }
                        i += 1;
                    }
                    continue;
                }

                if let Some(hashes) = st.in_raw_string {
                    if chars[i] == '"'
                        && i + 1 + hashes <= chars.len()
                        && chars[i + 1..i + 1 + hashes].iter().all(|&c| c == '#')
                    {
                        st.in_raw_string = None;
                        if st.doc_attr_depth == 0 {
                            self.non_ws_bytes += 1 + hashes;
                            line_code_buf.push('"');
                            for _ in 0..hashes {
                                line_code_buf.push('#');
                            }
                            has_non_ws_code = true;
                        }
                        i += 1 + hashes;
                    } else {
                        if st.doc_attr_depth == 0 && !chars[i].is_whitespace() {
                            self.non_ws_bytes += chars[i].len_utf8();
                        }
                        i += 1;
                    }
                    continue;
                }

                // Line comment ignores the rest of the line.
                if chars[i] == '/' && chars.get(i + 1) == Some(&'/') {
                    break;
                }
                // Block comment open.
                if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
                    st.block_comment_depth = 1;
                    i += 2;
                    continue;
                }

                // Inside `#[doc ...]` / `#![doc ...]` attribute: track balanced brackets while
                // honoring strings/comments, emitting zero code bytes or line length.
                if st.doc_attr_depth > 0 {
                    let prev_ident = i > 0 && is_ident_continue(chars[i - 1]);
                    if !prev_ident
                        && let Some((prefix_len, hashes)) = match_raw_string_open(&chars, i)
                    {
                        st.in_raw_string = Some(hashes);
                        i += prefix_len;
                        continue;
                    }
                    if !prev_ident && let Some(prefix_len) = match_string_open(&chars, i) {
                        st.in_string = true;
                        i += prefix_len;
                        continue;
                    }
                    if !prev_ident && let Some(char_len) = match_char_literal(&chars, i) {
                        i += char_len;
                        continue;
                    }
                    if chars[i] == '[' {
                        st.doc_attr_depth += 1;
                    } else if chars[i] == ']' {
                        st.doc_attr_depth -= 1;
                    }
                    i += 1;
                    continue;
                }

                // Normal code outside comments, strings, and doc attributes.
                let ch = chars[i];
                if ch.is_whitespace() {
                    line_code_buf.push(ch);
                    i += 1;
                    continue;
                }

                // `#[doc ...]` or `#![doc ...]`.
                if ch == '#'
                    && let Some(after_open) = match_doc_attr_open(&chars, i)
                {
                    st.doc_attr_depth = 1;
                    i = after_open;
                    continue;
                }

                // Raw string literal (`r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`).
                if let Some((prefix_len, hashes)) = match_raw_string_open(&chars, i) {
                    st.in_raw_string = Some(hashes);
                    self.non_ws_bytes += prefix_len;
                    for &c in &chars[i..i + prefix_len] {
                        line_code_buf.push(c);
                    }
                    has_non_ws_code = true;
                    if st.paren_depth == 0 && st.bracket_depth == 0 {
                        if st.at_item_start && st.expect_extern_abi {
                            st.expect_extern_abi = false;
                        } else {
                            st.at_item_start = false;
                            st.expect_vis_parens = false;
                            st.expect_extern_abi = false;
                            st.prev_was_continuation = false;
                        }
                    }
                    i += prefix_len;
                    continue;
                }

                // Normal / byte / C string literal (`"..."`, `b"..."`, `c"..."`).
                if let Some(prefix_len) = match_string_open(&chars, i) {
                    st.in_string = true;
                    self.non_ws_bytes += prefix_len;
                    for &c in &chars[i..i + prefix_len] {
                        line_code_buf.push(c);
                    }
                    has_non_ws_code = true;
                    if st.paren_depth == 0 && st.bracket_depth == 0 {
                        if st.at_item_start && st.expect_extern_abi {
                            st.expect_extern_abi = false;
                        } else {
                            st.at_item_start = false;
                            st.expect_vis_parens = false;
                            st.expect_extern_abi = false;
                            st.prev_was_continuation = false;
                        }
                    }
                    i += prefix_len;
                    continue;
                }

                // Char / byte-char literal (`'a'`, `'\''`, `b'"'`); lifetimes return `None`.
                if let Some(char_len) = match_char_literal(&chars, i) {
                    for &c in &chars[i..i + char_len] {
                        if !c.is_whitespace() {
                            self.non_ws_bytes += c.len_utf8();
                        }
                    }
                    if ch == 'b' {
                        line_code_buf.push_str("b''");
                    } else {
                        line_code_buf.push_str("''");
                    }
                    has_non_ws_code = true;
                    if st.paren_depth == 0 && st.bracket_depth == 0 {
                        st.at_item_start = false;
                        st.expect_vis_parens = false;
                        st.expect_extern_abi = false;
                        st.prev_was_continuation = false;
                    }
                    i += char_len;
                    continue;
                }

                // Raw identifier (`r#struct`, `r#fn`, etc.) — never a keyword.
                if ch == 'r'
                    && chars.get(i + 1) == Some(&'#')
                    && chars.get(i + 2).is_some_and(|&c| is_ident_start(c))
                {
                    let mut end = i + 3;
                    while end < chars.len() && is_ident_continue(chars[end]) {
                        end += 1;
                    }
                    for &c in &chars[i..end] {
                        line_code_buf.push(c);
                        self.non_ws_bytes += c.len_utf8();
                    }
                    has_non_ws_code = true;
                    if st.paren_depth == 0 && st.bracket_depth == 0 {
                        st.at_item_start = false;
                        st.expect_vis_parens = false;
                        st.expect_extern_abi = false;
                        st.prev_was_continuation = false;
                    }
                    i = end;
                    continue;
                }

                // Identifier or keyword.
                if is_ident_start(ch) {
                    let mut end = i + 1;
                    while end < chars.len() && is_ident_continue(chars[end]) {
                        end += 1;
                    }
                    let ident: String = chars[i..end].iter().collect();
                    line_code_buf.push_str(&ident);
                    self.non_ws_bytes += ident.len();
                    has_non_ws_code = true;
                    if st.paren_depth == 0 && st.bracket_depth == 0 {
                        if st.at_item_start {
                            match ident.as_str() {
                                "pub" => {
                                    st.expect_vis_parens = true;
                                    st.expect_extern_abi = false;
                                }
                                "async" | "unsafe" | "const" | "default" => {
                                    st.expect_vis_parens = false;
                                    st.expect_extern_abi = false;
                                }
                                "extern" => {
                                    st.expect_vis_parens = false;
                                    st.expect_extern_abi = true;
                                }
                                "fn" => {
                                    if next_non_ws_char(&chars, end) != Some('(') {
                                        items_on_line += 1;
                                    }
                                    st.at_item_start = false;
                                    st.expect_vis_parens = false;
                                    st.expect_extern_abi = false;
                                }
                                "struct" | "enum" | "trait" | "impl" => {
                                    items_on_line += 1;
                                    st.at_item_start = false;
                                    st.expect_vis_parens = false;
                                    st.expect_extern_abi = false;
                                }
                                _ => {
                                    st.at_item_start = false;
                                    st.expect_vis_parens = false;
                                    st.expect_extern_abi = false;
                                }
                            }
                        }
                        st.prev_was_continuation = false;
                    }
                    i = end;
                    continue;
                }

                // Two-character continuation operators `->` and `::`.
                if (ch == '-' && chars.get(i + 1) == Some(&'>'))
                    || (ch == ':' && chars.get(i + 1) == Some(&':'))
                {
                    let next_ch = chars[i + 1];
                    line_code_buf.push(ch);
                    line_code_buf.push(next_ch);
                    self.non_ws_bytes += 2;
                    has_non_ws_code = true;
                    if st.paren_depth == 0 && st.bracket_depth == 0 {
                        st.at_item_start = false;
                        st.expect_vis_parens = false;
                        st.expect_extern_abi = false;
                        st.prev_was_continuation = true;
                    }
                    i += 2;
                    continue;
                }

                // Single-character punctuation / delimiters.
                line_code_buf.push(ch);
                self.non_ws_bytes += ch.len_utf8();
                has_non_ws_code = true;
                match ch {
                    '(' => {
                        if st.paren_depth == 0
                            && st.bracket_depth == 0
                            && st.at_item_start
                            && st.expect_vis_parens
                        {
                            st.restore_item_start_at_paren = Some(0);
                        }
                        st.paren_depth += 1;
                        st.expect_vis_parens = false;
                        st.expect_extern_abi = false;
                    }
                    ')' => {
                        st.paren_depth = st.paren_depth.saturating_sub(1);
                        if st.restore_item_start_at_paren == Some(st.paren_depth) {
                            st.restore_item_start_at_paren = None;
                            st.at_item_start = true;
                            st.prev_was_continuation = false;
                        } else if st.paren_depth == 0 && st.bracket_depth == 0 {
                            st.at_item_start = false;
                            st.prev_was_continuation = false;
                        }
                    }
                    '[' => {
                        if st.bracket_depth == 0 && st.paren_depth == 0 && st.at_item_start {
                            st.restore_item_start_at_bracket = Some(0);
                        }
                        st.bracket_depth += 1;
                        st.expect_vis_parens = false;
                        st.expect_extern_abi = false;
                    }
                    ']' => {
                        st.bracket_depth = st.bracket_depth.saturating_sub(1);
                        if st.restore_item_start_at_bracket == Some(st.bracket_depth) {
                            st.restore_item_start_at_bracket = None;
                            st.at_item_start = true;
                            st.prev_was_continuation = false;
                        } else if st.paren_depth == 0 && st.bracket_depth == 0 {
                            st.at_item_start = false;
                            st.prev_was_continuation = false;
                        }
                    }
                    '#' => {
                        st.expect_vis_parens = false;
                        st.expect_extern_abi = false;
                    }
                    '!' => {
                        if !(st.at_item_start && chars.get(i + 1) == Some(&'['))
                            && st.paren_depth == 0
                            && st.bracket_depth == 0
                        {
                            st.at_item_start = false;
                            st.prev_was_continuation = false;
                        }
                        st.expect_vis_parens = false;
                        st.expect_extern_abi = false;
                    }
                    '{' | '}' | ';' => {
                        if st.paren_depth == 0 && st.bracket_depth == 0 {
                            st.at_item_start = true;
                            st.expect_vis_parens = false;
                            st.expect_extern_abi = false;
                            st.prev_was_continuation = false;
                        }
                    }
                    ':' | '=' | ',' | '+' | '&' | '.' => {
                        if st.paren_depth == 0 && st.bracket_depth == 0 {
                            st.at_item_start = false;
                            st.expect_vis_parens = false;
                            st.expect_extern_abi = false;
                            st.prev_was_continuation = true;
                        }
                    }
                    _ => {
                        if st.paren_depth == 0 && st.bracket_depth == 0 {
                            st.at_item_start = false;
                            st.expect_vis_parens = false;
                            st.expect_extern_abi = false;
                            st.prev_was_continuation = false;
                        }
                    }
                }
                i += 1;
            }

            if has_non_ws_code {
                let code_len = line_code_buf.trim_end().chars().count();
                self.max_code_line_length_observed =
                    self.max_code_line_length_observed.max(code_len);

                if let Some(limit) = self.policy.max_code_line_length
                    && code_len > limit
                {
                    self.violations.push(LineIntegrityViolation {
                        code: LineIntegrityViolationCode::LinePacking,
                        repo: repo.to_owned(),
                        path: path.to_owned(),
                        line: line_no,
                        observed: code_len,
                        limit,
                        detail: format!(
                            "code line length {code_len} exceeds max_code_line_length {limit}"
                        ),
                    });
                }

                if let Some(limit) = self.policy.max_items_per_line
                    && items_on_line > limit
                {
                    self.violations.push(LineIntegrityViolation {
                        code: LineIntegrityViolationCode::MultiItemLine,
                        repo: repo.to_owned(),
                        path: path.to_owned(),
                        line: line_no,
                        observed: items_on_line,
                        limit,
                        detail: format!(
                            "{items_on_line} top-level item declarations on one line exceeds max_items_per_line {limit}"
                        ),
                    });
                }
            }
        }
    }

    /// Finalize the scan, evaluating corpus-wide ceilings such as `max_non_ws_bytes`.
    pub fn finish(mut self) -> LineIntegrityReport {
        if let Some(limit) = self.policy.max_non_ws_bytes
            && self.non_ws_bytes > limit
        {
            self.violations.push(LineIntegrityViolation {
                code: LineIntegrityViolationCode::NonWsBytesCeiling,
                repo: String::new(),
                path: String::new(),
                line: 0,
                observed: self.non_ws_bytes,
                limit,
                detail: format!(
                    "total non-whitespace code bytes {} exceeds max_non_ws_bytes {limit}",
                    self.non_ws_bytes
                ),
            });
        }
        self.violations.sort_by(|a, b| {
            a.repo
                .cmp(&b.repo)
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
                .then_with(|| a.code.cmp(&b.code))
        });
        let passed = self.violations.is_empty();
        let summary = if passed {
            format!(
                "line integrity passed: {} file(s), {} non-ws byte(s), max code line {} char(s), 0 violation(s)",
                self.files_scanned, self.non_ws_bytes, self.max_code_line_length_observed
            )
        } else {
            let mut counts: BTreeMap<LineIntegrityViolationCode, usize> = BTreeMap::new();
            for v in &self.violations {
                *counts.entry(v.code).or_insert(0) += 1;
            }
            let codes: Vec<String> = counts
                .into_iter()
                .map(|(code, count)| format!("{}={count}", code.as_str()))
                .collect();
            format!(
                "line integrity FAILED: {} violation(s) [{}] ({} non-ws byte(s), max code line {} char(s))",
                self.violations.len(),
                codes.join(", "),
                self.non_ws_bytes,
                self.max_code_line_length_observed,
            )
        };
        LineIntegrityReport {
            non_ws_bytes: self.non_ws_bytes,
            max_code_line_length_observed: self.max_code_line_length_observed,
            files_scanned: self.files_scanned,
            violations: self.violations,
            passed,
            summary,
        }
    }
}

/// Pure, one-shot line-integrity scan over `(repo, path, source)` tuples.
pub fn scan_line_integrity<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>,
    policy: &RatchetPolicy,
) -> LineIntegrityReport {
    let mut scanner = LineIntegrityScanner::new(policy);
    for (repo, path, source) in files {
        scanner.scan_source(repo, path, source);
    }
    scanner.finish()
}

/// Build a deterministic [`SubtractiveScorecard`] nominating the single highest-leverage
/// duplication cluster (`estimated_removable_lines` desc, `member_count` desc, `canonical_hash` asc).
pub fn build_subtractive_scorecard(
    report: &AnalysisReport,
    diff: Option<&RatchetDiff>,
) -> SubtractiveScorecard {
    build_subtractive_scorecard_with_integrity(report, diff, None, false)
}

/// Like [`build_subtractive_scorecard`], attaching line-integrity and non-whitespace byte metrics.
pub fn build_subtractive_scorecard_with_integrity(
    report: &AnalysisReport,
    diff: Option<&RatchetDiff>,
    line_integrity: Option<&LineIntegrityReport>,
    line_integrity_enforced: bool,
) -> SubtractiveScorecard {
    let next_target = report
        .clusters
        .iter()
        .map(|cluster| NextSubtractionTarget {
            cluster_id: cluster.id.clone(),
            canonical_hash: cluster_canonical_hash(cluster),
            representative: representative(cluster),
            member_count: cluster.member_count,
            repo_count: cluster.repo_count,
            estimated_removable_lines: cluster.duplicated_lines,
        })
        .min_by(|a, b| {
            b.estimated_removable_lines
                .cmp(&a.estimated_removable_lines)
                .then_with(|| b.member_count.cmp(&a.member_count))
                .then_with(|| a.canonical_hash.cmp(&b.canonical_hash))
        });
    let ratchet_passed = match (diff, line_integrity) {
        (Some(d), Some(li)) => Some(d.passed && li.passed),
        (Some(d), None) => Some(d.passed),
        (None, Some(li)) if line_integrity_enforced || !li.passed => Some(li.passed),
        (None, _) => None,
    };
    SubtractiveScorecard {
        total_matches: report.matches.len(),
        total_clusters: report.clusters.len(),
        total_type_clusters: report.structural_type_clusters.len(),
        resolved_matches: diff.map_or(0, |d| d.resolved_match_count),
        resolved_clusters: diff.map_or(0, |d| d.resolved_cluster_count),
        shrunk_clusters: diff.map_or(0, |d| d.shrunk_cluster_count),
        resolved_type_clusters: diff.map_or(0, |d| d.resolved_type_cluster_count),
        unclaimed_headroom: diff.is_some_and(|d| d.unclaimed_headroom),
        ratchet_passed,
        non_ws_bytes: line_integrity.map_or(0, |li| li.non_ws_bytes),
        max_code_line_length_observed: line_integrity
            .map_or(0, |li| li.max_code_line_length_observed),
        line_packing_violations: line_integrity.map_or(0, |li| li.violations.len()),
        line_integrity_violations: line_integrity.map_or_else(Vec::new, |li| li.violations.clone()),
        next_target,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::tests::{SHARED_FN, low_threshold_config, report_for};

    const OTHER_FN: &str = r#"
pub fn tally(words: &[&str]) -> usize {
    let mut total = 0usize;
    for w in words {
        if w.len() > 4 && w.starts_with('a') {
            total += w.len() * 2;
        } else if w.is_empty() {
            total = total.saturating_sub(1);
        } else {
            total += 1;
        }
    }
    total
}
"#;

    const TYPE_A: &str = "pub struct Point { pub x: i64, pub y: i64, pub label: String }\n";
    const TYPE_B: &str = "pub struct Coord { pub x: i64, pub y: i64, pub label: String }\n";

    fn report(files: &[(&str, &str, &str)]) -> AnalysisReport {
        report_for(files, low_threshold_config())
    }

    fn two_repo() -> AnalysisReport {
        report(&[
            ("alpha", "src/lib.rs", SHARED_FN),
            ("beta", "src/lib.rs", SHARED_FN),
        ])
    }

    fn three_repo() -> AnalysisReport {
        report(&[
            ("alpha", "src/lib.rs", SHARED_FN),
            ("beta", "src/lib.rs", SHARED_FN),
            ("gamma", "src/lib.rs", SHARED_FN),
        ])
    }

    fn reversed(report: &AnalysisReport) -> AnalysisReport {
        let mut r = report.clone();
        r.matches.reverse();
        for m in &mut r.matches {
            std::mem::swap(&mut m.left, &mut m.right);
        }
        r.clusters.reverse();
        for c in &mut r.clusters {
            c.members.reverse();
        }
        r.structural_type_clusters.reverse();
        r
    }

    #[test]
    fn snapshot_round_trips_and_is_order_independent() {
        let r = report(&[
            (
                "alpha",
                "src/lib.rs",
                &format!("{SHARED_FN}{OTHER_FN}{TYPE_A}"),
            ),
            (
                "beta",
                "src/lib.rs",
                &format!("{SHARED_FN}{OTHER_FN}{TYPE_B}"),
            ),
            ("gamma", "src/lib.rs", SHARED_FN),
        ]);
        assert!(r.matches.len() >= 2);
        assert!(r.clusters.len() >= 2);
        assert_eq!(r.structural_type_clusters.len(), 1);

        let snap = BaselineSnapshot::from_report(&r);
        assert_eq!(snap.schema_version, BASELINE_SCHEMA_VERSION);
        assert_eq!(snap.match_fingerprints.len(), r.matches.len());
        assert_eq!(snap.cluster_member_counts.len(), r.clusters.len());
        assert!(!snap.unit_hashes.is_empty());

        let json = snap.to_json_pretty().unwrap();
        assert_eq!(BaselineSnapshot::from_json(&json).unwrap(), snap);
        assert_eq!(
            BaselineSnapshot::from_report(&reversed(&r))
                .to_json_pretty()
                .unwrap(),
            json
        );
    }

    #[test]
    fn snapshot_ignores_line_shifts() {
        let shifted = format!("\n\n// moved\n\n{SHARED_FN}");
        let a = BaselineSnapshot::from_report(&two_repo());
        let b = BaselineSnapshot::from_report(&report(&[
            ("alpha", "src/lib.rs", &shifted),
            ("beta", "src/lib.rs", SHARED_FN),
        ]));
        assert_eq!(a, b);
    }

    #[test]
    fn from_json_rejects_wrong_or_missing_schema_version() {
        let snap = BaselineSnapshot::from_report(&two_repo());
        let mut value = serde_json::to_value(&snap).unwrap();
        value["schema_version"] = serde_json::json!(2);
        let err = BaselineSnapshot::from_json(&value.to_string()).unwrap_err();
        assert!(err.contains("schema_version 2"), "{err}");

        let mut missing = serde_json::to_value(&snap).unwrap();
        missing.as_object_mut().unwrap().remove("schema_version");
        assert!(BaselineSnapshot::from_json(&missing.to_string()).is_err());
        assert!(BaselineSnapshot::from_json("not json").is_err());
    }

    #[test]
    fn identical_report_passes() {
        let r = two_repo();
        let snap = BaselineSnapshot::from_report(&r);
        let diff = diff_against_baseline(&snap, &reversed(&r), &RatchetPolicy::default());
        assert!(diff.passed, "{}", diff.summary);
        assert!(diff.new_matches.is_empty());
        assert!(diff.new_clusters.is_empty());
        assert!(diff.grown_clusters.is_empty());
        assert_eq!(diff.resolved_match_count, 0);
        assert_eq!(diff.resolved_cluster_count, 0);
        assert!(
            diff.summary.starts_with("ratchet passed: 0 new seam(s)"),
            "{}",
            diff.summary
        );
    }

    #[test]
    fn resolving_seams_passes_and_counts_resolutions() {
        let snap = BaselineSnapshot::from_report(&three_repo());

        let shrunk = diff_against_baseline(&snap, &two_repo(), &RatchetPolicy::default());
        assert!(shrunk.passed, "{}", shrunk.summary);
        assert!(shrunk.resolved_match_count > 0);
        assert_eq!(shrunk.resolved_cluster_count, 0);

        let gone = report(&[
            ("alpha", "src/lib.rs", SHARED_FN),
            ("beta", "src/lib.rs", OTHER_FN),
        ]);
        let diff = diff_against_baseline(&snap, &gone, &RatchetPolicy::default());
        assert!(diff.passed, "{}", diff.summary);
        assert_eq!(diff.resolved_match_count, snap.match_fingerprints.len());
        assert_eq!(diff.resolved_cluster_count, 1);
    }

    #[test]
    fn new_seam_and_cluster_fail_unless_budgeted() {
        let snap = BaselineSnapshot::from_report(&two_repo());
        let both = format!("{SHARED_FN}{OTHER_FN}");
        let current = report(&[
            ("alpha", "src/lib.rs", &both),
            ("beta", "src/lib.rs", &both),
        ]);

        let diff = diff_against_baseline(&snap, &current, &RatchetPolicy::default());
        assert!(!diff.passed);
        assert_eq!(diff.new_matches.len(), 1);
        assert_eq!(diff.new_matches[0].left.symbol, "tally");
        assert_eq!(diff.new_clusters.len(), 1);
        assert!(diff.grown_clusters.is_empty());
        assert!(
            diff.summary.starts_with("ratchet FAILED: 1 new seam(s)"),
            "{}",
            diff.summary
        );

        let seams_only = RatchetPolicy {
            max_new_seams: 1,
            ..RatchetPolicy::default()
        };
        assert!(!diff_against_baseline(&snap, &current, &seams_only).passed);
        let budgeted = RatchetPolicy {
            max_new_seams: 1,
            max_new_clusters: 1,
            ..RatchetPolicy::default()
        };
        assert!(diff_against_baseline(&snap, &current, &budgeted).passed);
    }

    #[test]
    fn grown_cluster_fails_only_when_growth_is_fatal() {
        let snap = BaselineSnapshot::from_report(&two_repo());
        let current = three_repo();
        let diff = diff_against_baseline(&snap, &current, &RatchetPolicy::default());
        assert!(!diff.passed);
        assert!(diff.new_clusters.is_empty());
        assert_eq!(diff.grown_clusters.len(), 1);
        let growth = &diff.grown_clusters[0];
        assert_eq!((growth.baseline_members, growth.current_members), (2, 3));
        assert_eq!(growth.representative, "alpha/src/lib.rs::checksum");
        assert!(!diff.new_matches.is_empty());

        let lenient = RatchetPolicy {
            max_new_seams: diff.new_matches.len(),
            fail_on_cluster_growth: false,
            ..RatchetPolicy::default()
        };
        let diff = diff_against_baseline(&snap, &current, &lenient);
        assert!(diff.passed, "{}", diff.summary);
        assert_eq!(diff.grown_clusters.len(), 1);
    }

    #[test]
    fn new_type_cluster_respects_budget() {
        let snap = BaselineSnapshot::from_report(&two_repo());
        let current = report(&[
            ("alpha", "src/lib.rs", &format!("{SHARED_FN}{TYPE_A}")),
            ("beta", "src/lib.rs", &format!("{SHARED_FN}{TYPE_B}")),
        ]);
        let diff = diff_against_baseline(&snap, &current, &RatchetPolicy::default());
        assert!(!diff.passed);
        assert_eq!(diff.new_type_clusters.len(), 1);
        assert!(diff.new_matches.is_empty());

        let budgeted = RatchetPolicy {
            max_new_type_clusters: 1,
            ..RatchetPolicy::default()
        };
        assert!(diff_against_baseline(&snap, &current, &budgeted).passed);

        let back = diff_against_baseline(
            &BaselineSnapshot::from_report(&current),
            &two_repo(),
            &RatchetPolicy::default(),
        );
        assert!(back.passed);
        assert_eq!(back.resolved_type_cluster_count, 1);
    }

    #[test]
    fn near_clone_growth_with_moved_canonical_hash_is_growth_not_new() {
        let mut current = three_repo();
        current.matches.clear();
        let cluster = &mut current.clusters[0];
        cluster.exact_kind = ExactMatchKind::NearClone;
        for (m, h) in cluster.members.iter_mut().zip(["bb", "cc", "aa"]) {
            m.strict_blake3 = h.repeat(32);
        }
        let mut baseline_report = current.clone();
        baseline_report.clusters[0].members.truncate(2);
        baseline_report.clusters[0].member_count = 2;
        let snap = BaselineSnapshot::from_report(&baseline_report);
        let expected_bb = format!("function:{}", "bb".repeat(32));
        let expected_aa = format!("function:{}", "aa".repeat(32));
        let keys: Vec<&String> = snap.cluster_member_counts.keys().collect();
        assert_eq!(keys, vec![&expected_bb]);

        // The new "aa" member becomes the canonical hash of the grown cluster.
        assert_eq!(cluster_canonical_hash(&current.clusters[0]), expected_aa);
        let diff = diff_against_baseline(&snap, &current, &RatchetPolicy::default());
        assert!(diff.new_clusters.is_empty(), "{}", diff.summary);
        assert_eq!(diff.grown_clusters.len(), 1);
        assert_eq!(diff.grown_clusters[0].canonical_hash, expected_bb);
        assert_eq!(diff.resolved_cluster_count, 0);
        assert!(!diff.passed);
    }

    #[test]
    fn function_and_method_clusters_with_identical_body_do_not_collide() {
        let method_a = format!("pub struct S1;\nimpl S1 {{\n{SHARED_FN}}}\n");
        let method_b = format!("pub struct S2;\nimpl S2 {{\n{SHARED_FN}}}\n");
        let base_report = two_repo();
        let snap = BaselineSnapshot::from_report(&base_report);
        assert_eq!(snap.cluster_member_counts.len(), 1);

        let with_methods = report(&[
            ("alpha", "src/lib.rs", &format!("{SHARED_FN}\n{method_a}")),
            ("beta", "src/lib.rs", &format!("{SHARED_FN}\n{method_b}")),
        ]);
        assert_eq!(with_methods.clusters.len(), 2);

        // Baseline containing both keeps two distinct kind-qualified keys.
        let both_snap = BaselineSnapshot::from_report(&with_methods);
        assert_eq!(both_snap.cluster_member_counts.len(), 2);
        assert!(
            both_snap
                .cluster_member_counts
                .keys()
                .any(|k| k.starts_with("function:"))
        );
        assert!(
            both_snap
                .cluster_member_counts
                .keys()
                .any(|k| k.starts_with("method:"))
        );

        // Adding the new Method cluster against a Function-only baseline MUST count as 1 new cluster.
        let policy = RatchetPolicy {
            max_new_seams: 10,
            max_new_clusters: 0,
            ..RatchetPolicy::default()
        };
        let diff = diff_against_baseline(&snap, &with_methods, &policy);
        assert_eq!(diff.new_clusters.len(), 1, "{}", diff.summary);
        assert_eq!(diff.new_clusters[0].kind, UnitKind::Method);
        assert!(!diff.passed);
    }

    #[test]
    fn baseline_cluster_key_is_claimed_at_most_once_across_primary_and_fallback() {
        let mut base = two_repo();
        base.matches.clear();
        for (m, h) in base.clusters[0].members.iter_mut().zip(["bb", "cc"]) {
            m.strict_blake3 = h.repeat(32);
            m.literal_blake3 = h.repeat(32);
        }
        let snap = BaselineSnapshot::from_report(&base);

        // Primary double-claim: two current clusters with the same canonical key.
        let mut dup_primary = base.clone();
        let mut clone_c = dup_primary.clusters[0].clone();
        clone_c.id = "seam-duplicate-primary".to_owned();
        dup_primary.clusters.push(clone_c);
        let diff_primary = diff_against_baseline(&snap, &dup_primary, &RatchetPolicy::default());
        assert_eq!(diff_primary.new_clusters.len(), 1, "{}", diff_primary.summary);
        assert!(!diff_primary.passed);

        // Fallback double-claim: two current clusters whose canonical hashes moved ("aa", "ab")
        // but both contain the baseline key's hash ("bb") as a member.
        let mut dup_fallback = base.clone();
        dup_fallback.clusters[0].id = "seam-fb-1".to_owned();
        dup_fallback.clusters[0].members[0].strict_blake3 = "aa".repeat(32);
        dup_fallback.clusters[0].members[0].literal_blake3 = "aa".repeat(32);
        dup_fallback.clusters[0].members[1].strict_blake3 = "bb".repeat(32);
        dup_fallback.clusters[0].members[1].literal_blake3 = "bb".repeat(32);

        let mut second_fb = dup_fallback.clusters[0].clone();
        second_fb.id = "seam-fb-2".to_owned();
        second_fb.members[0].strict_blake3 = "ab".repeat(32);
        second_fb.members[0].literal_blake3 = "ab".repeat(32);
        second_fb.members[1].strict_blake3 = "bb".repeat(32);
        second_fb.members[1].literal_blake3 = "bb".repeat(32);
        dup_fallback.clusters.push(second_fb);

        let diff_fb = diff_against_baseline(&snap, &dup_fallback, &RatchetPolicy::default());
        assert_eq!(diff_fb.new_clusters.len(), 1, "{}", diff_fb.summary);
        assert_eq!(diff_fb.resolved_cluster_count, 0);
        assert!(!diff_fb.passed);
    }

    #[test]
    fn zero_headroom_policy_fails_until_baseline_is_tightened() {
        let base_three = BaselineSnapshot::from_report(&three_repo());
        let shrunk_report = two_repo();

        // Default policy allows unclaimed headroom.
        let lenient = diff_against_baseline(&base_three, &shrunk_report, &RatchetPolicy::default());
        assert!(lenient.passed, "{}", lenient.summary);
        assert!(lenient.unclaimed_headroom);
        assert_eq!(lenient.shrunk_cluster_count, 1);

        // Zero-headroom policy fails closed until the baseline is tightened.
        let strict_zero = RatchetPolicy {
            fail_on_unclaimed_headroom: true,
            ..RatchetPolicy::default()
        };
        let blocked = diff_against_baseline(&base_three, &shrunk_report, &strict_zero);
        assert!(!blocked.passed, "{}", blocked.summary);
        assert!(blocked.unclaimed_headroom);
        assert!(blocked.summary.contains("UNCLAIMED HEADROOM"));

        // Tightening the baseline passes both zero-headroom and monotonicity checks.
        let tightened = BaselineSnapshot::from_report(&shrunk_report);
        assert!(check_baseline_monotonic(&base_three, &tightened).is_ok());
        let clean = diff_against_baseline(&tightened, &shrunk_report, &strict_zero);
        assert!(clean.passed, "{}", clean.summary);
        assert!(!clean.unclaimed_headroom);

        // Loosening back to three_repo fails monotonicity.
        let mono_errs = check_baseline_monotonic(&tightened, &base_three)
            .expect_err("loosening baseline must fail");
        assert!(mono_errs.iter().any(|e| e.contains("baseline loosened")));
    }

    #[test]
    fn subtractive_scorecard_nominates_highest_leverage_cluster() {
        let r = three_repo();
        let snap = BaselineSnapshot::from_report(&r);
        let shrunk = two_repo();
        let diff = diff_against_baseline(&snap, &shrunk, &RatchetPolicy::default());
        let card = build_subtractive_scorecard(&shrunk, Some(&diff));
        assert_eq!(card.total_clusters, 1);
        assert_eq!(card.shrunk_clusters, 1);
        assert!(card.unclaimed_headroom);
        assert_eq!(card.ratchet_passed, Some(true));
        let target = card.next_target.expect("target nominated");
        assert_eq!(target.member_count, 2);
        assert_eq!(target.representative, "alpha/src/lib.rs::checksum");
    }

    #[test]
    fn line_integrity_allows_clean_rustfmt_code_with_long_docs_and_compile_fail_doctests() {
        let src = r##"//! Module doc line that intentionally exceeds 120 characters to verify inner module doc comments are never flagged by max_code_line_length or multi-item checks: pub struct A {} pub struct B {}
/// Outer doc comment exceeding 120 characters with embedded item keywords pub fn foo() {} pub struct Bar {} impl Bar {} that must be ignored.
/* Block comment /* nested */ spanning
   a line well over 120 characters with pub struct FakeA {} pub struct FakeB {} pub fn fake_c() {} */
#[doc = "```compile_fail\nuse my_crate::SecretWitness; let _ = SecretWitness { raw: 0 }; pub struct A {} pub struct B {}\n```"]
#[doc = r#"
This multiline raw-string doc attribute contains brackets [1, 2, 3] and fake items pub struct X {} pub struct Y {} and a very long explanation line exceeding 140 characters.
"#]
pub struct CleanRecord<'a> {
    pub label: &'a str,
    pub quote_char: char,
}

impl<'a> CleanRecord<'a> {
    pub fn render(
        &self,
        out: &mut impl std::fmt::Write,
        callback: fn(u32) -> u32,
    ) -> impl std::fmt::Display {
        let _ = (out, callback, '"', '\'', '\\', b'"');
        let _long_msg = "a deliberately long string literal over 120 characters that rustfmt will never break and that contains pub struct Fake1 {} pub struct Fake2 {}";
        let _raw = r#"
            raw string interior exceeding 120 characters with pub struct Fake3 {} pub struct Fake4 {} and pub fn f1() {} pub fn f2() {}
        "#;
        self.label.len() // trailing comment that pushes raw line over 120 chars: pub struct Trail1 {} pub struct Trail2 {}
    }
}
"##;
        let policy = RatchetPolicy {
            max_code_line_length: Some(100),
            max_items_per_line: Some(1),
            max_non_ws_bytes: Some(10_000),
            ..RatchetPolicy::default()
        };
        let li = scan_line_integrity([("repo", "src/lib.rs", src)], &policy);
        assert!(li.passed, "{:?} | {}", li.violations, li.summary);
        assert!(li.violations.is_empty());
        assert_eq!(li.files_scanned, 1);
        assert!(li.max_code_line_length_observed <= 100);
        assert!(li.non_ws_bytes > 0);
    }

    #[test]
    fn line_integrity_rejects_horizontally_minified_long_code_line() {
        let long_line = "pub fn compute(a: u64, b: u64, c: u64, d: u64) -> u64 { let x = a.wrapping_add(b); let y = c.wrapping_mul(d); let z = x.wrapping_sub(y); z.rotate_left(3) }";
        assert!(long_line.len() > 120);
        let policy = RatchetPolicy {
            max_code_line_length: Some(120),
            max_items_per_line: Some(1),
            ..RatchetPolicy::default()
        };
        let li = scan_line_integrity([("repo", "src/packed.rs", long_line)], &policy);
        assert!(!li.passed);
        assert_eq!(li.max_code_line_length_observed, long_line.len());
        assert_eq!(li.violations.len(), 1);
        assert_eq!(
            li.violations[0].code,
            LineIntegrityViolationCode::LinePacking
        );
        assert_eq!(li.violations[0].code.as_str(), E_VEIN_LINE_PACKING);
        assert_eq!(li.violations[0].line, 1);
        assert_eq!(li.violations[0].observed, long_line.len());
        assert_eq!(li.violations[0].limit, 120);
        assert!(li.summary.contains(E_VEIN_LINE_PACKING), "{}", li.summary);
    }

    #[test]
    fn line_integrity_rejects_multi_item_single_line_packing() {
        let packed = "\
pub struct A {} pub struct B {}
pub fn one() {} fn two() {}
pub enum Kind { X } impl Kind {}
pub trait T {} struct S;
#[inline] pub(crate) fn f() {} #[inline] pub(super) fn g() {}
#[doc = \"ok\"] pub struct C {} pub struct D {}
";
        let policy = RatchetPolicy {
            max_code_line_length: Some(200),
            max_items_per_line: Some(1),
            ..RatchetPolicy::default()
        };
        let li = scan_line_integrity([("repo", "src/multi.rs", packed)], &policy);
        assert!(!li.passed);
        assert_eq!(li.violations.len(), 6, "{:?}", li.violations);
        for (idx, v) in li.violations.iter().enumerate() {
            assert_eq!(v.code, LineIntegrityViolationCode::MultiItemLine);
            assert_eq!(v.code.as_str(), E_VEIN_MULTI_ITEM_LINE);
            assert_eq!(v.line, idx + 1);
            assert_eq!(v.observed, 2);
            assert_eq!(v.limit, 1);
        }
        assert!(
            li.summary.contains(E_VEIN_MULTI_ITEM_LINE),
            "{}",
            li.summary
        );
    }

    #[test]
    fn line_integrity_enforces_non_ws_bytes_ceiling_and_is_invariant_to_minification() {
        let pretty = r#"
/// Doc comment ignored by non-whitespace code byte counter.
#[doc = "```compile_fail\nlet _ = 1;\n```"]
pub fn add(a: u64, b: u64) -> u64 {
    a + b
}
"#;
        let minified = "pub fn add(a:u64,b:u64)->u64{a+b}";
        let expected_bytes = "pubfnadd(a:u64,b:u64)->u64{a+b}".len();

        let exact_ceiling = RatchetPolicy {
            max_non_ws_bytes: Some(expected_bytes),
            ..RatchetPolicy::default()
        };
        let r_pretty = scan_line_integrity([("repo", "src/a.rs", pretty)], &exact_ceiling);
        let r_min = scan_line_integrity([("repo", "src/a.rs", minified)], &exact_ceiling);
        assert_eq!(r_pretty.non_ws_bytes, expected_bytes);
        assert_eq!(r_min.non_ws_bytes, expected_bytes);
        assert!(r_pretty.passed);
        assert!(r_min.passed);

        let tight_ceiling = RatchetPolicy {
            max_non_ws_bytes: Some(expected_bytes - 1),
            ..RatchetPolicy::default()
        };
        let failed = scan_line_integrity([("repo", "src/a.rs", minified)], &tight_ceiling);
        assert!(!failed.passed);
        assert_eq!(failed.violations.len(), 1);
        assert_eq!(
            failed.violations[0].code,
            LineIntegrityViolationCode::NonWsBytesCeiling
        );
        assert_eq!(
            failed.violations[0].code.as_str(),
            E_VEIN_NON_WS_BYTES_CEILING
        );
        assert_eq!(failed.violations[0].observed, expected_bytes);
        assert_eq!(failed.violations[0].limit, expected_bytes - 1);
        assert!(
            failed.summary.contains(E_VEIN_NON_WS_BYTES_CEILING),
            "{}",
            failed.summary
        );
    }

    #[test]
    fn scorecard_surfaces_line_integrity_metrics_and_fails_ratchet_on_violation() {
        let shrunk = two_repo();
        let policy = RatchetPolicy {
            max_items_per_line: Some(1),
            ..RatchetPolicy::default()
        };
        let li = scan_line_integrity(
            [("alpha", "src/lib.rs", "pub struct A {} pub struct B {}")],
            &policy,
        );
        let card = build_subtractive_scorecard_with_integrity(&shrunk, None, Some(&li), true);
        assert_eq!(card.non_ws_bytes, li.non_ws_bytes);
        assert_eq!(
            card.max_code_line_length_observed,
            "pub struct A {} pub struct B {}".len()
        );
        assert_eq!(card.line_packing_violations, 1);
        assert_eq!(card.ratchet_passed, Some(false));
        let json = serde_json::to_string(&card).unwrap();
        assert!(json.contains("\"non_ws_bytes\""), "{json}");
        assert!(json.contains("\"max_code_line_length_observed\""), "{json}");
        assert!(json.contains("\"line_packing_violations\":1"), "{json}");
        assert!(json.contains(E_VEIN_MULTI_ITEM_LINE), "{json}");
    }
}
