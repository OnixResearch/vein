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

/// Build a deterministic [`SubtractiveScorecard`] nominating the single highest-leverage
/// duplication cluster (`estimated_removable_lines` desc, `member_count` desc, `canonical_hash` asc).
pub fn build_subtractive_scorecard(
    report: &AnalysisReport,
    diff: Option<&RatchetDiff>,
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
    SubtractiveScorecard {
        total_matches: report.matches.len(),
        total_clusters: report.clusters.len(),
        total_type_clusters: report.structural_type_clusters.len(),
        resolved_matches: diff.map_or(0, |d| d.resolved_match_count),
        resolved_clusters: diff.map_or(0, |d| d.resolved_cluster_count),
        shrunk_clusters: diff.map_or(0, |d| d.shrunk_cluster_count),
        resolved_type_clusters: diff.map_or(0, |d| d.resolved_type_cluster_count),
        unclaimed_headroom: diff.is_some_and(|d| d.unclaimed_headroom),
        ratchet_passed: diff.map(|d| d.passed),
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
}
