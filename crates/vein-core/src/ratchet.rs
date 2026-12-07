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
//! * **Cluster canonical hash** ([`cluster_canonical_hash`]): the smallest member hash of
//!   the kind the cluster is exact on (`strict_blake3` for exact-AST and near-clone
//!   clusters, `literal_blake3` for literal-parameterized ones). When a cluster's
//!   canonical hash moves (a new member sorts first, or its exact kind weakens), the
//!   diff falls back to any member hash that names an otherwise-unmatched baseline
//!   cluster, so growth is reported as growth rather than as a new cluster.
//! * **Type cluster key**: `shape_blake3`.
//!
//! `report.matches` is capped by `max_matches`; seams beyond the cap are invisible to
//! both the snapshot and the diff.

use std::collections::{BTreeMap, BTreeSet};

use crate::cluster::{SeamCluster, StructuralTypeCluster};
use crate::config::RatchetPolicy;
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind};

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
    pub resolved_cluster_count: usize,
    pub new_type_clusters: Vec<StructuralTypeCluster>,
    pub resolved_type_cluster_count: usize,
    pub passed: bool,
    pub summary: String,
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
    match kind {
        ExactMatchKind::ExactNormalizedAst => "exact-normalized-ast",
        ExactMatchKind::LiteralParameterized => "literal-parameterized",
        ExactMatchKind::NearClone => "near-clone",
    }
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

/// Stable identity of a seam cluster that survives member order and line shifts: the
/// smallest member hash of the kind the cluster is exact on.
pub fn cluster_canonical_hash(cluster: &SeamCluster) -> String {
    cluster
        .members
        .iter()
        .map(|u| cluster_member_hash(cluster.exact_kind, u))
        .filter(|h| !h.is_empty())
        .min()
        .unwrap_or(cluster.id.as_str())
        .to_owned()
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

    // Seam clusters: exact canonical-hash matches first, then member-hash fallback
    // against baseline clusters nothing claimed yet.
    let mut keyed_clusters: Vec<(String, &SeamCluster)> = current
        .clusters
        .iter()
        .map(|c| (cluster_canonical_hash(c), c))
        .collect();
    keyed_clusters.sort_by(|(ka, a), (kb, b)| ka.cmp(kb).then_with(|| a.id.cmp(&b.id)));
    let primary_hits: BTreeSet<&str> = keyed_clusters
        .iter()
        .map(|(k, _)| k.as_str())
        .filter(|k| baseline.cluster_member_counts.contains_key(*k))
        .collect();
    let mut matched_keys: BTreeSet<&str> = primary_hits.clone();
    let mut new_clusters = Vec::new();
    let mut grown_clusters = Vec::new();
    for (key, cluster) in &keyed_clusters {
        let baseline_key: Option<&str> = if primary_hits.contains(key.as_str()) {
            Some(key.as_str())
        } else {
            let candidates: BTreeSet<&str> = cluster
                .members
                .iter()
                .flat_map(|u| [unit_hash(u), unit_literal_hash(u)])
                .collect();
            candidates.into_iter().find(|h| {
                baseline.cluster_member_counts.contains_key(*h) && !primary_hits.contains(h)
            })
        };
        match baseline_key.and_then(|k| baseline.cluster_member_counts.get_key_value(k)) {
            Some((k, &baseline_members)) => {
                matched_keys.insert(k.as_str());
                if cluster.member_count > baseline_members {
                    grown_clusters.push(ClusterGrowth {
                        canonical_hash: k.clone(),
                        representative: representative(cluster),
                        baseline_members,
                        current_members: cluster.member_count,
                    });
                }
            }
            None => new_clusters.push((*cluster).clone()),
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

    let passed = new_matches.len() <= policy.max_new_seams
        && new_clusters.len() <= policy.max_new_clusters
        && (!policy.fail_on_cluster_growth || grown_clusters.is_empty())
        && new_type_clusters.len() <= policy.max_new_type_clusters;
    let summary = format!(
        "ratchet {}: {} new seam(s) (budget {}), {} new cluster(s) (budget {}), {} grown cluster(s) ({}), {} new type cluster(s) (budget {}); resolved {} seam(s), {} cluster(s), {} type cluster(s)",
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
        resolved_type_cluster_count,
    );

    RatchetDiff {
        new_matches,
        resolved_match_count,
        new_clusters,
        grown_clusters,
        resolved_cluster_count,
        new_type_clusters,
        resolved_type_cluster_count,
        passed,
        summary,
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
        let keys: Vec<&String> = snap.cluster_member_counts.keys().collect();
        assert_eq!(keys, vec![&"bb".repeat(32)]);

        // The new "aa" member becomes the canonical hash of the grown cluster.
        assert_eq!(
            cluster_canonical_hash(&current.clusters[0]),
            "aa".repeat(32)
        );
        let diff = diff_against_baseline(&snap, &current, &RatchetPolicy::default());
        assert!(diff.new_clusters.is_empty(), "{}", diff.summary);
        assert_eq!(diff.grown_clusters.len(), 1);
        assert_eq!(diff.grown_clusters[0].canonical_hash, "bb".repeat(32));
        assert_eq!(diff.resolved_cluster_count, 0);
        assert!(!diff.passed);
    }
}
