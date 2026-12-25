//! Pure `.vein.toml` repository/fleet configuration.
//!
//! Callers read the file themselves and hand its contents to
//! [`VeinFileConfig::parse_toml`]; this module never touches the filesystem.
//!
//! ```toml
//! exclude = ["vendor/**", "generated/*.rs"]
//! min_fn_tokens = 60
//! min_jaccard = 0.4
//! include_tests = false
//! include_same_repo = true
//!
//! [allowlist]
//! hashes = ["3f9a1c2b"]                       # strict/literal BLAKE3 prefix or full hash
//! symbols = ["new", "repo::src/lib.rs::parse"] # exact symbol or repo::path::symbol
//!
//! [ratchet]
//! max_new_seams = 0
//! max_new_clusters = 0
//! fail_on_cluster_growth = true
//! max_new_type_clusters = 0
//! max_code_line_length = 120
//! max_items_per_line = 1
//! max_non_ws_bytes = 250000
//!
//! [consolidate]
//! shared_crate_name = "crunch-digest-core"
//! exclude_symbols = ["legacy_compat_hex"]
//! auto_rustfmt = false
//!
//! [consolidate.canonical]
//! is_blake3_hex = "crunch-digest-core::valid_digest"
//! ```

use std::collections::{BTreeMap, BTreeSet};

use crate::cluster::{
    SeamCluster, StructuralTypeCluster, TypeMemberRef, classify_seam, crate_prefix, roi_score,
};
use crate::index::{
    AnalysisConfig, AnalysisReport, BlockDetectionPolicy, CodeUnitRef, CrossRepoPolicy,
    DepMatchScope, TestPolicy,
};

/// Length of a full BLAKE3 hex digest.
const BLAKE3_HEX_LEN: usize = 64;

/// Parsed `.vein.toml`. Every threshold is optional; unset values keep the caller's base
/// [`AnalysisConfig`].
#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct VeinFileConfig {
    /// Glob/path patterns the caller's file walk should exclude (not applied by
    /// [`VeinFileConfig::filter_report`]; walking is the caller's job).
    pub exclude: Vec<String>,
    pub min_fn_tokens: Option<usize>,
    pub min_file_tokens: Option<usize>,
    /// Setting this enables sub-function block detection with the given minimum.
    pub min_block_tokens: Option<usize>,
    pub min_jaccard: Option<f64>,
    pub min_containment: Option<f64>,
    pub min_shared_shingles: Option<usize>,
    pub max_matches: Option<usize>,
    /// `true` -> [`TestPolicy::IncludeTests`], `false` -> [`TestPolicy::ExcludeTests`].
    pub include_tests: Option<bool>,
    /// `true` -> [`CrossRepoPolicy::IncludeSameRepo`], `false` ->
    /// [`CrossRepoPolicy::CrossRepoOnly`].
    pub include_same_repo: Option<bool>,
    /// When `true`, allow matches/clusters between overlapping or nested spans in the
    /// same `(repo, path)` file (default `false`: disjoint-span matching only).
    pub allow_nested_same_file_seams: Option<bool>,
    pub allowlist: AllowlistConfig,
    pub ratchet: RatchetPolicy,
    #[serde(default)]
    pub consolidate: ConsolidateFileConfig,
}

/// Declarative consolidation recipe (`[consolidate]` table in `.vein.toml`).
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ConsolidateFileConfig {
    /// Preferred name for the synthesized `#![no_std]` shared crate.
    pub shared_crate_name: Option<String>,
    /// Maps a domain/symbol name (e.g. `"is_blake3_hex"`) to a preferred canonical name
    /// (e.g. `"valid_digest"` or `"crunch-digest-core::valid_digest"`).
    pub canonical: BTreeMap<String, String>,
    /// Symbol names excluded from consolidation planning.
    pub exclude_symbols: Vec<String>,
    /// Whether callers should run `rustfmt` automatically on consolidated output (default `false`).
    pub auto_rustfmt: bool,
}

/// Known, accepted duplication that must not be reported.
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct AllowlistConfig {
    /// Hex BLAKE3 prefixes or full hashes matched against a unit's `strict_blake3`,
    /// `literal_blake3`, or legacy `blake3`, and against a type cluster's `shape_blake3`.
    pub hashes: Vec<String>,
    /// Exact symbol names, or `repo::path::symbol` for one specific site.
    pub symbols: Vec<String>,
}

/// CI ratchet budgets for duplication introduced relative to a baseline, plus
/// source-line honesty ceilings (anti-line-packing and non-whitespace byte ceilings).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct RatchetPolicy {
    pub max_new_seams: usize,
    pub max_new_clusters: usize,
    pub fail_on_cluster_growth: bool,
    pub max_new_type_clusters: usize,
    /// When `true`, fail closed if duplication shrank relative to the baseline (resolved seams,
    /// resolved or shrunk clusters, or resolved type clusters) without tightening the baseline
    /// via `--save-baseline` in the same change.
    pub fail_on_unclaimed_headroom: bool,
    /// Optional maximum character length for any non-comment, non-`#[doc = ...]` source code
    /// line (`E_VEIN_LINE_PACKING`).
    #[serde(default)]
    pub max_code_line_length: Option<usize>,
    /// Optional maximum top-level item declarations (`pub fn`, `fn`, `pub struct`, `struct`,
    /// `pub enum`, `enum`, `pub trait`, `trait`, `impl`) allowed on a single code line
    /// (`E_VEIN_MULTI_ITEM_LINE`).
    #[serde(default)]
    pub max_items_per_line: Option<usize>,
    /// Optional monotonic ceiling on total non-whitespace code bytes across scanned files
    /// (`E_VEIN_NON_WS_BYTES_CEILING`).
    #[serde(default)]
    pub max_non_ws_bytes: Option<usize>,
    /// When `true`, allow seams between overlapping or nested line spans within the same
    /// file (default `false`: disjoint-span matching only).
    #[serde(default)]
    pub allow_nested_same_file_seams: bool,
}

impl RatchetPolicy {
    /// Whether any anti-line-packing or non-whitespace byte ceiling is configured.
    pub fn has_line_integrity_checks(&self) -> bool {
        self.max_code_line_length.is_some()
            || self.max_items_per_line.is_some()
            || self.max_non_ws_bytes.is_some()
    }
}

impl Default for RatchetPolicy {
    fn default() -> Self {
        Self {
            max_new_seams: 0,
            max_new_clusters: 0,
            fail_on_cluster_growth: true,
            max_new_type_clusters: 0,
            fail_on_unclaimed_headroom: false,
            max_code_line_length: None,
            max_items_per_line: None,
            max_non_ws_bytes: None,
            allow_nested_same_file_seams: false,
        }
    }
}

impl VeinFileConfig {
    /// Parse and validate `.vein.toml` contents. Unknown keys, non-finite or
    /// out-of-range (`0.0..=1.0`) similarity thresholds, and malformed allowlist entries
    /// are rejected.
    pub fn parse_toml(input: &str) -> Result<Self, String> {
        let config: Self = toml::from_str(input).map_err(|e| format!("invalid .vein.toml: {e}"))?;
        config.validate()?;
        Ok(config)
    }

    /// Check every invariant [`VeinFileConfig::parse_toml`] enforces.
    pub fn validate(&self) -> Result<(), String> {
        for (name, value) in [
            ("min_jaccard", self.min_jaccard),
            ("min_containment", self.min_containment),
        ] {
            if let Some(v) = value
                && !valid_ratio(v)
            {
                return Err(format!(
                    "invalid .vein.toml: `{name}` must be a finite number in 0.0..=1.0, got {v}"
                ));
            }
        }
        for hash in &self.allowlist.hashes {
            if hash.is_empty()
                || hash.len() > BLAKE3_HEX_LEN
                || !hash.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err(format!(
                    "invalid .vein.toml: allowlist hash `{hash}` must be 1..={BLAKE3_HEX_LEN} hex characters"
                ));
            }
        }
        if self.allowlist.symbols.iter().any(|s| s.trim().is_empty()) {
            return Err("invalid .vein.toml: allowlist symbols must be non-empty".to_owned());
        }
        if let Some(name) = &self.consolidate.shared_crate_name
            && name.trim().is_empty()
        {
            return Err(
                "invalid .vein.toml: consolidate.shared_crate_name must be non-empty".to_owned(),
            );
        }
        for (sym, target) in &self.consolidate.canonical {
            let target_leaf = target.rsplit("::").next().unwrap_or(target).trim();
            if sym.trim().is_empty() || target.trim().is_empty() || target_leaf.is_empty() {
                return Err(
                    "invalid .vein.toml: consolidate.canonical entries must be non-empty"
                        .to_owned(),
                );
            }
        }
        if self
            .consolidate
            .exclude_symbols
            .iter()
            .any(|s| s.trim().is_empty())
        {
            return Err(
                "invalid .vein.toml: consolidate.exclude_symbols must be non-empty".to_owned(),
            );
        }
        Ok(())
    }

    /// Overlay the set fields onto `base`. Similarity thresholds that fail validation
    /// (possible only when the struct was built without [`VeinFileConfig::parse_toml`])
    /// leave the base value untouched.
    pub fn apply_to_analysis_config(&self, base: AnalysisConfig) -> AnalysisConfig {
        let mut config = base;
        if let Some(v) = self.min_fn_tokens {
            config.min_fn_tokens = v;
        }
        if let Some(v) = self.min_file_tokens {
            config.min_file_tokens = v;
        }
        if let Some(min_block_tokens) = self.min_block_tokens {
            config.block_detection = BlockDetectionPolicy::Enabled { min_block_tokens };
        }
        if let Some(v) = self.min_jaccard.filter(|&v| valid_ratio(v)) {
            config.min_jaccard = v;
        }
        if let Some(v) = self.min_containment.filter(|&v| valid_ratio(v)) {
            config.min_containment = v;
        }
        if let Some(v) = self.min_shared_shingles {
            config.min_shared_shingles = v;
        }
        if let Some(v) = self.max_matches {
            config.max_matches = v;
        }
        if let Some(include) = self.include_tests {
            config.test_policy = if include {
                TestPolicy::IncludeTests
            } else {
                TestPolicy::ExcludeTests
            };
        }
        if let Some(include) = self.include_same_repo {
            config.cross_repo = if include {
                CrossRepoPolicy::IncludeSameRepo
            } else {
                CrossRepoPolicy::CrossRepoOnly
            };
        }
        if let Some(allow) = self.allow_nested_same_file_seams {
            config.allow_nested_same_file_seams = allow;
        } else if self.ratchet.allow_nested_same_file_seams {
            config.allow_nested_same_file_seams = true;
        }
        config
    }

    /// Remove allowlisted duplication from `report`, keeping single-repo clusters.
    ///
    /// Equivalent to [`VeinFileConfig::filter_report_for_policy`] with
    /// [`CrossRepoPolicy::IncludeSameRepo`].
    pub fn filter_report(&self, report: AnalysisReport) -> AnalysisReport {
        self.filter_report_for_policy(report, CrossRepoPolicy::IncludeSameRepo)
    }

    /// Remove allowlisted duplication from `report` while enforcing `cross_repo`.
    ///
    /// Equivalent to [`VeinFileConfig::filter_report_for_policies`] with
    /// [`DepMatchScope::FirstPartyVsDeps`].
    pub fn filter_report_for_policy(
        &self,
        report: AnalysisReport,
        cross_repo: CrossRepoPolicy,
    ) -> AnalysisReport {
        self.filter_report_for_policies(report, cross_repo, DepMatchScope::FirstPartyVsDeps)
    }

    /// Remove allowlisted duplication from `report` while enforcing `cross_repo` and
    /// `dep_match_scope`.
    ///
    /// * A match is dropped when either side is allowlisted, or when both sides are
    ///   dependencies under [`DepMatchScope::FirstPartyVsDeps`].
    /// * Allowlisted members are removed from seam and structural type clusters; a
    ///   cluster left with fewer than two members — or fewer than two distinct
    ///   repositories under [`CrossRepoPolicy::CrossRepoOnly`], or zero first-party
    ///   members under [`DepMatchScope::FirstPartyVsDeps`] — is dropped, otherwise
    ///   its counts, category, and category-weighted ROI are recomputed (its `id`
    ///   keeps the unfiltered seam identity, and the edge statistics
    ///   `min_jaccard`/`avg_jaccard` are unchanged). A type cluster whose
    ///   `shape_blake3` is allowlisted is dropped whole.
    /// * Clusters are re-sorted with the analyzer's ordering, so output stays
    ///   deterministic.
    pub fn filter_report_for_policies(
        &self,
        report: AnalysisReport,
        cross_repo: CrossRepoPolicy,
        dep_match_scope: DepMatchScope,
    ) -> AnalysisReport {
        let allow = Allowlist::new(&self.allowlist);
        if allow.is_empty()
            && cross_repo == CrossRepoPolicy::IncludeSameRepo
            && dep_match_scope == DepMatchScope::IncludeDepVsDep
        {
            return report;
        }
        let mut report = report;
        if !allow.is_empty() || dep_match_scope == DepMatchScope::FirstPartyVsDeps {
            report.matches.retain(|m| {
                let scope_ok = dep_match_scope == DepMatchScope::IncludeDepVsDep
                    || m.left.role.is_first_party()
                    || m.right.role.is_first_party();
                scope_ok && !allow.admits_unit(&m.left) && !allow.admits_unit(&m.right)
            });
        }

        report.clusters = report
            .clusters
            .into_iter()
            .filter_map(|c| filter_seam_cluster(c, &allow, cross_repo, dep_match_scope))
            .collect();
        report.clusters.sort_by(|a, b| {
            b.roi_score
                .total_cmp(&a.roi_score)
                .then_with(|| b.duplicated_lines.cmp(&a.duplicated_lines))
                .then_with(|| a.id.cmp(&b.id))
        });

        report.structural_type_clusters = report
            .structural_type_clusters
            .into_iter()
            .filter_map(|c| filter_type_cluster(c, &allow, cross_repo, dep_match_scope))
            .collect();
        report.structural_type_clusters.sort_by(|a, b| {
            b.member_count
                .cmp(&a.member_count)
                .then_with(|| b.repo_count.cmp(&a.repo_count))
                .then_with(|| a.shape_blake3.cmp(&b.shape_blake3))
        });
        report
    }
}

fn valid_ratio(v: f64) -> bool {
    v.is_finite() && (0.0..=1.0).contains(&v)
}

/// Normalized allowlist: lowercase hash prefixes and exact symbol patterns.
struct Allowlist<'a> {
    hash_prefixes: Vec<String>,
    symbols: BTreeSet<&'a str>,
}

impl<'a> Allowlist<'a> {
    fn new(config: &'a AllowlistConfig) -> Self {
        let mut hash_prefixes: Vec<String> = config
            .hashes
            .iter()
            .filter(|h| !h.is_empty())
            .map(|h| h.to_ascii_lowercase())
            .collect();
        hash_prefixes.sort();
        hash_prefixes.dedup();
        Self {
            hash_prefixes,
            symbols: config
                .symbols
                .iter()
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
                .collect(),
        }
    }

    fn is_empty(&self) -> bool {
        self.hash_prefixes.is_empty() && self.symbols.is_empty()
    }

    fn admits_hash(&self, hash: &str) -> bool {
        !hash.is_empty()
            && self
                .hash_prefixes
                .iter()
                .any(|p| hash.to_ascii_lowercase().starts_with(p))
    }

    fn admits_symbol(&self, repo: &str, path: &str, symbol: &str) -> bool {
        self.symbols.contains(symbol)
            || self
                .symbols
                .contains(format!("{repo}::{path}::{symbol}").as_str())
    }

    fn admits_unit(&self, unit: &CodeUnitRef) -> bool {
        self.admits_hash(&unit.strict_blake3)
            || self.admits_hash(&unit.literal_blake3)
            || self.admits_hash(&unit.blake3)
            || self.admits_symbol(&unit.repo, &unit.path, &unit.symbol)
    }

    fn admits_type_member(&self, member: &TypeMemberRef) -> bool {
        self.admits_symbol(&member.repo, &member.path, &member.name)
    }
}

fn filter_seam_cluster(
    cluster: SeamCluster,
    allow: &Allowlist<'_>,
    cross_repo: CrossRepoPolicy,
    dep_match_scope: DepMatchScope,
) -> Option<SeamCluster> {
    let mut cluster = cluster;
    let before = cluster.members.len();
    cluster.members.retain(|m| !allow.admits_unit(m));
    if cluster.members.len() < 2 {
        return None;
    }
    if dep_match_scope == DepMatchScope::FirstPartyVsDeps
        && !cluster.members.iter().any(|m| m.role.is_first_party())
    {
        return None;
    }
    if cluster.members.len() == before {
        if cross_repo == CrossRepoPolicy::CrossRepoOnly && cluster.repo_count < 2 {
            return None;
        }
        return Some(cluster);
    }
    let members = &cluster.members;
    cluster.member_count = members.len();
    cluster.repo_count = members
        .iter()
        .map(|m| m.repo.as_str())
        .collect::<BTreeSet<_>>()
        .len();
    if cross_repo == CrossRepoPolicy::CrossRepoOnly && cluster.repo_count < 2 {
        return None;
    }
    cluster.crate_count = members
        .iter()
        .map(|m| (m.repo.as_str(), crate_prefix(&m.path)))
        .collect::<BTreeSet<_>>()
        .len();
    cluster.avg_lines = members.iter().map(|m| m.line_count).sum::<usize>() / members.len();
    cluster.duplicated_lines = (cluster.member_count - 1) * cluster.avg_lines;
    cluster.category = classify_seam(members);
    cluster.roi_score = roi_score(
        cluster.exact_kind,
        cluster.avg_jaccard,
        cluster.duplicated_lines,
        cluster.repo_count,
        cluster.crate_count,
    ) * cluster.category.roi_multiplier();
    Some(cluster)
}

fn filter_type_cluster(
    cluster: StructuralTypeCluster,
    allow: &Allowlist<'_>,
    cross_repo: CrossRepoPolicy,
    dep_match_scope: DepMatchScope,
) -> Option<StructuralTypeCluster> {
    if allow.admits_hash(&cluster.shape_blake3) {
        return None;
    }
    let mut cluster = cluster;
    cluster.members.retain(|m| !allow.admits_type_member(m));
    if cluster.members.len() < 2 {
        return None;
    }
    if dep_match_scope == DepMatchScope::FirstPartyVsDeps
        && !cluster.members.iter().any(|m| m.role.is_first_party())
    {
        return None;
    }
    cluster.member_count = cluster.members.len();
    cluster.repo_count = cluster
        .members
        .iter()
        .map(|m| m.repo.as_str())
        .collect::<BTreeSet<_>>()
        .len();
    if cross_repo == CrossRepoPolicy::CrossRepoOnly && cluster.repo_count < 2 {
        return None;
    }
    Some(cluster)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::Analyzer;

    pub(crate) const SHARED_FN: &str = r#"
pub fn checksum(values: &[u64]) -> u64 {
    let mut acc = 0u64;
    for (i, v) in values.iter().enumerate() {
        if v % 3 == 0 {
            acc = acc.wrapping_mul(31).wrapping_add(*v ^ (i as u64));
        } else {
            acc = acc.rotate_left(7) ^ v.wrapping_mul(17);
        }
    }
    acc
}
"#;

    pub(crate) fn report_for(
        files: &[(&str, &str, &str)],
        config: AnalysisConfig,
    ) -> AnalysisReport {
        let mut analyzer = Analyzer::new(config);
        for (repo, path, src) in files {
            analyzer.ingest_source(repo, path, src);
        }
        analyzer.finish()
    }

    pub(crate) fn low_threshold_config() -> AnalysisConfig {
        // File-level units are excluded so each fixture's seams are exactly its functions.
        AnalysisConfig {
            min_fn_tokens: 10,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 3,
            ..AnalysisConfig::default()
        }
    }

    #[test]
    fn parses_full_config_and_applies_overrides() {
        let cfg = VeinFileConfig::parse_toml(
            r#"
exclude = ["vendor/**"]
min_fn_tokens = 60
min_file_tokens = 200
min_block_tokens = 25
min_jaccard = 0.4
min_containment = 0.75
min_shared_shingles = 12
max_matches = 7
include_tests = true
include_same_repo = true

[allowlist]
hashes = ["ABCDEF12"]
symbols = ["new"]

[ratchet]
max_new_seams = 2
fail_on_cluster_growth = false
fail_on_unclaimed_headroom = true
max_code_line_length = 120
max_items_per_line = 1
max_non_ws_bytes = 50000
"#,
        )
        .unwrap();
        assert_eq!(cfg.exclude, vec!["vendor/**".to_owned()]);
        assert_eq!(cfg.allowlist.hashes, vec!["ABCDEF12".to_owned()]);
        assert_eq!(
            cfg.ratchet,
            RatchetPolicy {
                max_new_seams: 2,
                max_new_clusters: 0,
                fail_on_cluster_growth: false,
                max_new_type_clusters: 0,
                fail_on_unclaimed_headroom: true,
                max_code_line_length: Some(120),
                max_items_per_line: Some(1),
                max_non_ws_bytes: Some(50_000),
                allow_nested_same_file_seams: false,
            }
        );
        assert!(cfg.ratchet.has_line_integrity_checks());

        let applied = cfg.apply_to_analysis_config(AnalysisConfig::default());
        assert_eq!(applied.min_fn_tokens, 60);
        assert_eq!(applied.min_file_tokens, 200);
        assert_eq!(
            applied.block_detection,
            BlockDetectionPolicy::Enabled {
                min_block_tokens: 25
            }
        );
        assert_eq!(applied.min_jaccard, 0.4);
        assert_eq!(applied.min_containment, 0.75);
        assert_eq!(applied.min_shared_shingles, 12);
        assert_eq!(applied.max_matches, 7);
        assert_eq!(applied.test_policy, TestPolicy::IncludeTests);
        assert_eq!(applied.cross_repo, CrossRepoPolicy::IncludeSameRepo);
        // Untouched fields keep the base.
        assert_eq!(
            applied.shingle_width,
            AnalysisConfig::default().shingle_width
        );
    }

    #[test]
    fn empty_config_is_identity_with_default_ratchet() {
        let cfg = VeinFileConfig::parse_toml("").unwrap();
        assert_eq!(cfg, VeinFileConfig::default());
        assert!(cfg.ratchet.fail_on_cluster_growth);
        let base = AnalysisConfig {
            min_fn_tokens: 99,
            test_policy: TestPolicy::TestsOnly,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..AnalysisConfig::default()
        };
        let applied = cfg.apply_to_analysis_config(base);
        assert_eq!(applied.min_fn_tokens, 99);
        assert_eq!(applied.test_policy, TestPolicy::TestsOnly);
        assert_eq!(applied.cross_repo, CrossRepoPolicy::IncludeSameRepo);
        assert_eq!(applied.block_detection, BlockDetectionPolicy::Disabled);
    }

    #[test]
    fn false_flags_select_restrictive_policies() {
        let cfg = VeinFileConfig::parse_toml("include_tests = false\ninclude_same_repo = false\n")
            .unwrap();
        let base = AnalysisConfig {
            test_policy: TestPolicy::IncludeTests,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..AnalysisConfig::default()
        };
        let applied = cfg.apply_to_analysis_config(base);
        assert_eq!(applied.test_policy, TestPolicy::ExcludeTests);
        assert_eq!(applied.cross_repo, CrossRepoPolicy::CrossRepoOnly);
    }

    #[test]
    fn rejects_unknown_fields_at_every_level() {
        for input in [
            "min_fn_tokenz = 3\n",
            "[allowlist]\npaths = [\"x\"]\n",
            "[ratchet]\nmax_new_seam = 1\n",
        ] {
            let err = VeinFileConfig::parse_toml(input).unwrap_err();
            assert!(err.contains("unknown field"), "{input:?} -> {err}");
        }
    }

    #[test]
    fn rejects_nan_infinite_and_out_of_range_thresholds() {
        for input in [
            "min_jaccard = nan\n",
            "min_jaccard = inf\n",
            "min_jaccard = 1.5\n",
            "min_containment = -0.1\n",
            "min_containment = -inf\n",
        ] {
            let err = VeinFileConfig::parse_toml(input).unwrap_err();
            assert!(err.contains("0.0..=1.0"), "{input:?} -> {err}");
        }
        assert!(VeinFileConfig::parse_toml("min_jaccard = 0.0\nmin_containment = 1.0\n").is_ok());
    }

    #[test]
    fn rejects_malformed_allowlist_entries() {
        for input in [
            "[allowlist]\nhashes = [\"\"]\n",
            "[allowlist]\nhashes = [\"xyz\"]\n",
            "[allowlist]\nsymbols = [\"  \"]\n",
        ] {
            assert!(VeinFileConfig::parse_toml(input).is_err(), "{input:?}");
        }
        let too_long = format!("[allowlist]\nhashes = [\"{}\"]\n", "a".repeat(65));
        assert!(VeinFileConfig::parse_toml(&too_long).is_err());
    }

    #[test]
    fn apply_ignores_invalid_thresholds_on_hand_built_config() {
        let cfg = VeinFileConfig {
            min_jaccard: Some(f64::NAN),
            min_containment: Some(2.0),
            ..VeinFileConfig::default()
        };
        assert!(cfg.validate().is_err());
        let base = AnalysisConfig::default();
        let applied = cfg.apply_to_analysis_config(base.clone());
        assert_eq!(applied.min_jaccard, base.min_jaccard);
        assert_eq!(applied.min_containment, base.min_containment);
    }

    fn three_repo_report() -> AnalysisReport {
        report_for(
            &[
                ("alpha", "src/lib.rs", SHARED_FN),
                ("beta", "src/lib.rs", SHARED_FN),
                ("gamma", "src/util.rs", SHARED_FN),
            ],
            low_threshold_config(),
        )
    }

    #[test]
    fn filter_report_suppresses_allowlisted_hash_prefix() {
        let report = three_repo_report();
        assert!(!report.matches.is_empty());
        assert_eq!(report.clusters.len(), 1);
        let strict = report.matches[0].left.strict_blake3.clone();
        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: vec![strict[..10].to_ascii_uppercase()],
                symbols: Vec::new(),
            },
            ..VeinFileConfig::default()
        };
        assert!(cfg.validate().is_ok());
        let filtered = cfg.filter_report(report);
        assert!(filtered.matches.is_empty());
        assert!(filtered.clusters.is_empty());
    }

    #[test]
    fn filter_report_suppresses_qualified_symbol_and_shrinks_cluster() {
        let report = three_repo_report();
        let original = report.clusters[0].clone();
        assert_eq!(original.member_count, 3);
        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: Vec::new(),
                symbols: vec!["gamma::src/util.rs::checksum".to_owned()],
            },
            ..VeinFileConfig::default()
        };
        let filtered = cfg.filter_report(report);
        assert!(!filtered.matches.is_empty());
        assert!(
            filtered
                .matches
                .iter()
                .all(|m| m.left.repo != "gamma" && m.right.repo != "gamma")
        );
        assert_eq!(filtered.clusters.len(), 1);
        let c = &filtered.clusters[0];
        assert_eq!(c.id, original.id);
        assert_eq!(c.member_count, 2);
        assert_eq!(c.repo_count, 2);
        assert_eq!(c.members.len(), 2);
        assert!(c.roi_score < original.roi_score);
        assert_eq!(c.duplicated_lines, c.avg_lines);
    }

    #[test]
    fn filter_report_bare_symbol_suppresses_every_site() {
        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: Vec::new(),
                symbols: vec!["checksum".to_owned()],
            },
            ..VeinFileConfig::default()
        };
        let filtered = cfg.filter_report(three_repo_report());
        assert!(filtered.matches.is_empty());
        assert!(filtered.clusters.is_empty());
    }

    #[test]
    fn filter_report_with_empty_allowlist_is_identity() {
        let report = three_repo_report();
        let filtered = VeinFileConfig::default().filter_report(report.clone());
        assert_eq!(
            serde_json::to_string(&filtered).unwrap(),
            serde_json::to_string(&report).unwrap()
        );
    }

    fn type_report() -> AnalysisReport {
        let ty = "pub struct Point { pub x: i64, pub y: i64, pub label: String }\n";
        let ty2 = "pub struct Coord { pub x: i64, pub y: i64, pub label: String }\n";
        let ty3 = "pub struct Spot { pub x: i64, pub y: i64, pub label: String }\n";
        report_for(
            &[
                ("alpha", "src/a.rs", ty),
                ("beta", "src/b.rs", ty2),
                ("gamma", "src/c.rs", ty3),
            ],
            low_threshold_config(),
        )
    }

    #[test]
    fn filter_report_handles_structural_type_clusters() {
        let report = type_report();
        assert_eq!(report.structural_type_clusters.len(), 1);
        let shape = report.structural_type_clusters[0].shape_blake3.clone();

        let by_shape = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: vec![shape[..12].to_owned()],
                symbols: Vec::new(),
            },
            ..VeinFileConfig::default()
        };
        assert!(
            by_shape
                .filter_report(report.clone())
                .structural_type_clusters
                .is_empty()
        );

        let by_name = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: Vec::new(),
                symbols: vec!["Spot".to_owned()],
            },
            ..VeinFileConfig::default()
        };
        let filtered = by_name.filter_report(report);
        assert_eq!(filtered.structural_type_clusters.len(), 1);
        let c = &filtered.structural_type_clusters[0];
        assert_eq!(c.member_count, 2);
        assert_eq!(c.repo_count, 2);
        assert!(c.members.iter().all(|m| m.name != "Spot"));
    }

    #[test]
    fn filter_report_for_policy_drops_single_repo_ghost_clusters_in_cross_repo_mode() {
        let ty_a = "pub struct PointA { pub x: i64, pub y: i64, pub label: String }\n";
        let ty_b = "pub struct PointB { pub x: i64, pub y: i64, pub label: String }\n";
        let ty_c = "pub struct PointC { pub x: i64, pub y: i64, pub label: String }\n";
        let report = report_for(
            &[
                ("repo-a", "src/a1.rs", &format!("{SHARED_FN}\n{ty_a}")),
                ("repo-a", "src/a2.rs", &format!("{SHARED_FN}\n{ty_b}")),
                ("repo-b", "src/b1.rs", &format!("{SHARED_FN}\n{ty_c}")),
            ],
            low_threshold_config(),
        );
        assert!(!report.matches.is_empty());
        assert_eq!(report.clusters.len(), 1);
        assert_eq!(report.clusters[0].repo_count, 2);
        assert_eq!(report.structural_type_clusters.len(), 1);
        assert_eq!(report.structural_type_clusters[0].repo_count, 2);

        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: Vec::new(),
                symbols: vec![
                    "repo-b::src/b1.rs::checksum".to_owned(),
                    "repo-b::src/b1.rs::PointC".to_owned(),
                ],
            },
            ..VeinFileConfig::default()
        };

        // CrossRepoOnly drops clusters whose remaining members all live in repo-a.
        let cross_only =
            cfg.filter_report_for_policy(report.clone(), CrossRepoPolicy::CrossRepoOnly);
        assert!(cross_only.matches.is_empty());
        assert!(cross_only.clusters.is_empty());
        assert!(cross_only.structural_type_clusters.is_empty());

        // IncludeSameRepo (and backward-compatible filter_report) retains the 2-member same-repo clusters.
        let same_repo = cfg.filter_report(report);
        assert!(same_repo.matches.is_empty());
        assert_eq!(same_repo.clusters.len(), 1);
        assert_eq!(same_repo.clusters[0].repo_count, 1);
        assert_eq!(same_repo.structural_type_clusters.len(), 1);
        assert_eq!(same_repo.structural_type_clusters[0].repo_count, 1);
    }

    #[test]
    fn unvalidated_empty_hash_in_allowlist_does_not_suppress_everything() {
        let report = three_repo_report();
        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: vec![String::new()],
                symbols: vec!["   ".to_owned()],
            },
            ..VeinFileConfig::default()
        };
        let filtered = cfg.filter_report_for_policy(report.clone(), CrossRepoPolicy::CrossRepoOnly);
        assert_eq!(filtered.matches.len(), report.matches.len());
        assert_eq!(filtered.clusters.len(), report.clusters.len());
    }

    #[test]
    fn filter_seam_cluster_reclassifies_and_applies_category_roi_multiplier() {
        use crate::cluster::SeamCategory;
        use crate::index::SourceRole;

        let mut analyzer = Analyzer::new(low_threshold_config());
        analyzer.set_repo_role(
            "dep:cargo:hashlib@1.0.0",
            SourceRole::DirectDependency,
            Some("hashlib".to_owned()),
        );
        analyzer.ingest_source("alpha", "src/lib.rs", SHARED_FN);
        analyzer.ingest_source("beta", "src/lib.rs", SHARED_FN);
        analyzer.ingest_source("dep:cargo:hashlib@1.0.0", "src/lib.rs", SHARED_FN);
        let report = analyzer.finish();
        assert_eq!(report.clusters.len(), 1);
        assert_eq!(report.clusters[0].category, SeamCategory::DependencyReuse);

        // Allowlisting the dependency member shrinks the cluster to two first-party
        // repos, reclassifying it from DependencyReuse (1.35x) to Logic (1.0x).
        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: Vec::new(),
                symbols: vec!["dep:cargo:hashlib@1.0.0::src/lib.rs::checksum".to_owned()],
            },
            ..VeinFileConfig::default()
        };
        let filtered = cfg.filter_report_for_policies(
            report,
            CrossRepoPolicy::CrossRepoOnly,
            DepMatchScope::FirstPartyVsDeps,
        );
        assert_eq!(filtered.clusters.len(), 1);
        let c = &filtered.clusters[0];
        assert_eq!(c.category, SeamCategory::Logic);
        let expected_roi = roi_score(
            c.exact_kind,
            c.avg_jaccard,
            c.duplicated_lines,
            c.repo_count,
            c.crate_count,
        ) * SeamCategory::Logic.roi_multiplier();
        assert!((c.roi_score - expected_roi).abs() < 1e-9);

        // A TraitBoilerplate cluster retains its 0.20x ROI multiplier after shrinking.
        let disp = |ty: &str| {
            format!(
                "use std::fmt;\npub struct {ty}(pub u64, pub u64);\nimpl fmt::Display for {ty} {{\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{\n        let mut acc = self.0.wrapping_mul(31);\n        acc = acc.wrapping_add(self.1 ^ 7);\n        write!(f, \"{{acc}}-{{}}\", self.0)\n    }}\n}}\n"
            )
        };
        let mut boiler_analyzer = Analyzer::new(low_threshold_config());
        boiler_analyzer.ingest_source("a", "src/lib.rs", &disp("Alpha"));
        boiler_analyzer.ingest_source("b", "src/lib.rs", &disp("Beta"));
        boiler_analyzer.ingest_source("c", "src/lib.rs", &disp("Gamma"));
        let boiler_report = boiler_analyzer.finish();
        assert_eq!(boiler_report.clusters.len(), 1);
        assert_eq!(
            boiler_report.clusters[0].category,
            SeamCategory::TraitBoilerplate
        );
        let gamma_sym = boiler_report.clusters[0]
            .members
            .iter()
            .find(|m| m.repo == "c")
            .unwrap()
            .symbol
            .clone();
        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: Vec::new(),
                symbols: vec![format!("c::src/lib.rs::{gamma_sym}")],
            },
            ..VeinFileConfig::default()
        };
        let filtered = cfg.filter_report_for_policies(
            boiler_report,
            CrossRepoPolicy::CrossRepoOnly,
            DepMatchScope::FirstPartyVsDeps,
        );
        assert_eq!(filtered.clusters.len(), 1);
        let c = &filtered.clusters[0];
        assert_eq!(c.category, SeamCategory::TraitBoilerplate);
        let expected_boiler_roi = roi_score(
            c.exact_kind,
            c.avg_jaccard,
            c.duplicated_lines,
            c.repo_count,
            c.crate_count,
        ) * SeamCategory::TraitBoilerplate.roi_multiplier();
        assert!((c.roi_score - expected_boiler_roi).abs() < 1e-9);
    }

    #[test]
    fn filter_report_for_policies_drops_dep_only_ghost_clusters() {
        use crate::index::SourceRole;

        let ty_fp = "pub struct RecordA { pub x: i64, pub y: i64, pub label: String }\n";
        let ty_d1 = "pub struct RecordB { pub x: i64, pub y: i64, pub label: String }\n";
        let ty_d2 = "pub struct RecordC { pub x: i64, pub y: i64, pub label: String }\n";
        let mut analyzer = Analyzer::new(AnalysisConfig {
            dep_match_scope: DepMatchScope::FirstPartyVsDeps,
            ..low_threshold_config()
        });
        analyzer.set_repo_role(
            "dep:cargo:lib1@1.0.0",
            SourceRole::DirectDependency,
            Some("lib1".to_owned()),
        );
        analyzer.set_repo_role(
            "dep:cargo:lib2@1.0.0",
            SourceRole::DirectDependency,
            Some("lib2".to_owned()),
        );
        analyzer.ingest_source("app", "src/lib.rs", &format!("{SHARED_FN}\n{ty_fp}"));
        analyzer.ingest_source(
            "dep:cargo:lib1@1.0.0",
            "src/lib.rs",
            &format!("{SHARED_FN}\n{ty_d1}"),
        );
        analyzer.ingest_source(
            "dep:cargo:lib2@1.0.0",
            "src/lib.rs",
            &format!("{SHARED_FN}\n{ty_d2}"),
        );
        let report = analyzer.finish();
        assert_eq!(report.clusters.len(), 1);
        assert_eq!(report.clusters[0].member_count, 3);
        assert_eq!(report.structural_type_clusters.len(), 1);
        assert_eq!(report.structural_type_clusters[0].member_count, 3);

        // Allowlisting the only first-party member leaves only dependency members.
        let cfg = VeinFileConfig {
            allowlist: AllowlistConfig {
                hashes: Vec::new(),
                symbols: vec![
                    "app::src/lib.rs::checksum".to_owned(),
                    "app::src/lib.rs::RecordA".to_owned(),
                ],
            },
            ..VeinFileConfig::default()
        };
        let fp_vs_deps = cfg.filter_report_for_policies(
            report.clone(),
            CrossRepoPolicy::CrossRepoOnly,
            DepMatchScope::FirstPartyVsDeps,
        );
        assert!(fp_vs_deps.matches.is_empty());
        assert!(fp_vs_deps.clusters.is_empty());
        assert!(fp_vs_deps.structural_type_clusters.is_empty());

        // Under IncludeDepVsDep, the two remaining dependency members survive.
        let inc_dep = cfg.filter_report_for_policies(
            report,
            CrossRepoPolicy::CrossRepoOnly,
            DepMatchScope::IncludeDepVsDep,
        );
        assert_eq!(inc_dep.clusters.len(), 1);
        assert_eq!(inc_dep.clusters[0].member_count, 2);
        assert_eq!(inc_dep.structural_type_clusters.len(), 1);
        assert_eq!(inc_dep.structural_type_clusters[0].member_count, 2);
    }

    #[test]
    fn parses_consolidate_recipe_and_preserves_backwards_compat() {
        let cfg = VeinFileConfig::parse_toml(
            r#"
[consolidate]
shared_crate_name = "crunch-digest-core"
exclude_symbols = ["legacy_hex_check", "compat_digest"]
auto_rustfmt = true

[consolidate.canonical]
is_blake3_hex = "crunch-digest-core::valid_digest"
is_sha1_hex = "valid_sha1"
"#,
        )
        .unwrap();

        assert_eq!(
            cfg.consolidate.shared_crate_name.as_deref(),
            Some("crunch-digest-core")
        );
        assert_eq!(
            cfg.consolidate.exclude_symbols,
            vec!["legacy_hex_check".to_owned(), "compat_digest".to_owned()]
        );
        assert!(cfg.consolidate.auto_rustfmt);
        assert_eq!(
            cfg.consolidate
                .canonical
                .get("is_blake3_hex")
                .map(String::as_str),
            Some("crunch-digest-core::valid_digest")
        );
        assert_eq!(
            cfg.consolidate
                .canonical
                .get("is_sha1_hex")
                .map(String::as_str),
            Some("valid_sha1")
        );

        // Partial [consolidate] defaults omitted fields cleanly.
        let partial =
            VeinFileConfig::parse_toml("[consolidate]\nshared_crate_name = \"core\"\n").unwrap();
        assert_eq!(
            partial.consolidate.shared_crate_name.as_deref(),
            Some("core")
        );
        assert!(partial.consolidate.canonical.is_empty());
        assert!(partial.consolidate.exclude_symbols.is_empty());
        assert!(!partial.consolidate.auto_rustfmt);

        // Omitting [consolidate] remains 100% backwards-compatible.
        let legacy = VeinFileConfig::parse_toml("min_fn_tokens = 42\n").unwrap();
        assert_eq!(legacy.consolidate, ConsolidateFileConfig::default());
        assert!(!legacy.consolidate.auto_rustfmt);
    }

    #[test]
    fn rejects_unknown_and_malformed_consolidate_fields() {
        let err = VeinFileConfig::parse_toml("[consolidate]\nunknown_knob = true\n").unwrap_err();
        assert!(err.contains("unknown field"), "{err}");

        for bad in [
            "[consolidate]\nshared_crate_name = \"  \"\n",
            "[consolidate]\nexclude_symbols = [\" \"]\n",
            "[consolidate.canonical]\nis_blake3_hex = \"\"\n",
            "[consolidate.canonical]\nis_blake3_hex = \"crate::\"\n",
        ] {
            assert!(
                VeinFileConfig::parse_toml(bad).is_err(),
                "expected error for `{bad}`"
            );
        }
    }

    #[test]
    fn legacy_ratchet_table_without_line_integrity_fields_remains_compatible() {
        let cfg = VeinFileConfig::parse_toml(
            r#"
[ratchet]
max_new_seams = 0
max_new_clusters = 0
fail_on_cluster_growth = true
max_new_type_clusters = 0
fail_on_unclaimed_headroom = true
"#,
        )
        .unwrap();
        assert_eq!(cfg.ratchet.max_code_line_length, None);
        assert_eq!(cfg.ratchet.max_items_per_line, None);
        assert_eq!(cfg.ratchet.max_non_ws_bytes, None);
        assert!(!cfg.ratchet.allow_nested_same_file_seams);
        assert!(!cfg.ratchet.has_line_integrity_checks());
    }

    #[test]
    fn allow_nested_same_file_seams_parses_at_top_level_and_ratchet_table() {
        let default_cfg = VeinFileConfig::parse_toml("").unwrap();
        assert!(!default_cfg.apply_to_analysis_config(AnalysisConfig::default()).allow_nested_same_file_seams);

        let ratchet_on = VeinFileConfig::parse_toml(
            "[ratchet]\nallow_nested_same_file_seams = true\n",
        )
        .unwrap();
        assert!(ratchet_on.ratchet.allow_nested_same_file_seams);
        assert!(
            ratchet_on
                .apply_to_analysis_config(AnalysisConfig::default())
                .allow_nested_same_file_seams
        );

        let top_off_overrides = VeinFileConfig::parse_toml(
            "allow_nested_same_file_seams = false\n[ratchet]\nallow_nested_same_file_seams = true\n",
        )
        .unwrap();
        assert!(
            !top_off_overrides
                .apply_to_analysis_config(AnalysisConfig {
                    allow_nested_same_file_seams: true,
                    ..AnalysisConfig::default()
                })
                .allow_nested_same_file_seams
        );
    }
}
