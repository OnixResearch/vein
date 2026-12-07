//! Two-tier clone discovery over 64-bit shingle sets.
//!
//! * **Tier 1 (exact):** units are bucketed by `(kind, strict_blake3)` and
//!   `(kind, literal_blake3)` (legacy `blake3` when neither is set). Every bucket of
//!   `>= 2` eligible units is an exact equivalence group regardless of its size; all
//!   members land in one [`SeamCluster`] while `report.matches` gets a capped set of
//!   representative pairs.
//! * **Tier 2 (near clones):** each exact group collapses to its canonical member, so
//!   Tier 2 never re-reports Tier 1 pairs. Small inputs (`units.len() <=
//!   lsh_threshold_units`) use an exact inverted index; larger inputs use MinHash
//!   (128 slots) with 16×8 LSH banding, then verify Jaccard/containment exactly.
//!
//! Scoring is single-threaded and uses only ordered collections, and units are
//! visited in [`canonical_unit_order`], so the report is a pure function of the
//! *set* of input units: ingestion order never changes matches, clusters, or order.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::cluster::{
    ClusterEdge, DisjointSet, SeamCluster, StructuralTypeCluster, TypeShape,
    build_seam_clusters, build_structural_type_clusters, canonical_unit_order,
};
use crate::intern::{MinHashSignature, lsh_band_keys, sorted_intersection_count};
use crate::normalize::UnitKind;

/// Controls whether similarity matches must cross repository boundaries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CrossRepoPolicy {
    CrossRepoOnly,
    IncludeSameRepo,
}

/// Controls whether test code participates in analysis.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TestPolicy {
    #[default]
    ExcludeTests,
    IncludeTests,
    TestsOnly,
}

impl TestPolicy {
    fn admits(self, is_test: bool) -> bool {
        match self {
            TestPolicy::ExcludeTests => !is_test,
            TestPolicy::IncludeTests => true,
            TestPolicy::TestsOnly => is_test,
        }
    }
}

/// Controls whether sub-function AST blocks are extracted and matched.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum BlockDetectionPolicy {
    #[default]
    Disabled,
    Enabled {
        min_block_tokens: usize,
    },
}

/// Configuration for the structural similarity analyzer (no bare booleans).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AnalysisConfig {
    pub shingle_width: usize,
    pub min_fn_tokens: usize,
    pub min_file_tokens: usize,
    pub min_shared_shingles: usize,
    /// Retained for configuration compatibility; candidate discovery no longer
    /// prunes shingles by document frequency.
    pub max_shingle_doc_freq: usize,
    pub min_jaccard: f64,
    pub min_containment: f64,
    pub min_type_repos: usize,
    pub max_matches: usize,
    pub cross_repo: CrossRepoPolicy,
    #[serde(default)]
    pub test_policy: TestPolicy,
    /// Above this many units, Tier 2 switches from the exact inverted index to MinHash/LSH.
    #[serde(default = "default_lsh_threshold_units")]
    pub lsh_threshold_units: usize,
    /// Sub-function AST block clone detection policy.
    #[serde(default)]
    pub block_detection: BlockDetectionPolicy,
}

fn default_lsh_threshold_units() -> usize {
    256
}

impl Default for AnalysisConfig {
    fn default() -> Self {
        Self {
            shingle_width: 5,
            min_fn_tokens: 45,
            min_file_tokens: 150,
            min_shared_shingles: 10,
            max_shingle_doc_freq: 16,
            min_jaccard: 0.25,
            min_containment: 0.50,
            min_type_repos: 3,
            max_matches: 100,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            test_policy: TestPolicy::ExcludeTests,
            lsh_threshold_units: default_lsh_threshold_units(),
            block_detection: BlockDetectionPolicy::Disabled,
        }
    }
}

/// Indexed unit metadata stored in the analyzer.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CodeUnitRef {
    pub repo: String,
    pub path: String,
    pub kind: UnitKind,
    pub symbol: String,
    pub start_line: usize,
    pub end_line: usize,
    pub line_count: usize,
    pub token_count: usize,
    pub blake3: String,
    /// Hash of the normalized stream with literal values preserved.
    #[serde(default)]
    pub strict_blake3: String,
    /// Hash of the normalized stream with literals parameterized.
    #[serde(default)]
    pub literal_blake3: String,
    #[serde(default)]
    pub is_test: bool,
}

/// One discovered structural similarity seam between two code units.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CloneMatch {
    pub kind: UnitKind,
    pub jaccard: f64,
    pub containment: f64,
    pub shared_shingles: usize,
    pub exact_ast_match: ExactMatchKind,
    pub left: CodeUnitRef,
    pub right: CodeUnitRef,
}

/// Explicit enum instead of a bare boolean for exact AST identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExactMatchKind {
    ExactNormalizedAst,
    LiteralParameterized,
    NearClone,
}

/// A domain type name (`struct`, `enum`, or `trait`) independently declared across multiple repos.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct RepeatedType {
    pub name: String,
    pub repo_count: usize,
    pub repos: Vec<String>,
}

/// Current [`AnalysisReport`] JSON schema version.
///
/// * `1`: no `schema_version` field; `exact_ast_match` is `exact-normalized-ast` or
///   `near-clone`.
/// * `2`: adds `schema_version`, `clusters`, `structural_type_clusters`, per-unit
///   `strict_blake3`/`literal_blake3`/`is_test`, and `literal-parameterized` matches.
pub const REPORT_SCHEMA_VERSION: u32 = 2;

/// Version assumed when deserializing a report without `schema_version` (v1 JSON).
fn legacy_schema_version() -> u32 {
    1
}

/// Full deterministic report produced by [`crate::Analyzer::finish`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AnalysisReport {
    /// JSON schema version; [`REPORT_SCHEMA_VERSION`] for new reports, `1` for legacy JSON.
    #[serde(default = "legacy_schema_version")]
    pub schema_version: u32,
    pub files_indexed: usize,
    pub files_skipped_parse_error: usize,
    pub units_indexed: usize,
    pub matches: Vec<CloneMatch>,
    pub repeated_types: Vec<RepeatedType>,
    #[serde(default)]
    pub clusters: Vec<SeamCluster>,
    #[serde(default)]
    pub structural_type_clusters: Vec<StructuralTypeCluster>,
}

impl AnalysisReport {
    /// Downgrade to schema v1 semantics for legacy consumers: `schema_version = 1` and
    /// every `literal-parameterized` tag (on matches and clusters) becomes
    /// `exact-normalized-ast`, the v1 tag for literal-abstracted AST identity.
    pub fn to_v1_compat(&self) -> Self {
        let v1_kind = |kind: ExactMatchKind| match kind {
            ExactMatchKind::LiteralParameterized => ExactMatchKind::ExactNormalizedAst,
            other => other,
        };
        let mut report = self.clone();
        report.schema_version = 1;
        for m in &mut report.matches {
            m.exact_ast_match = v1_kind(m.exact_ast_match);
        }
        for c in &mut report.clusters {
            c.exact_kind = v1_kind(c.exact_kind);
        }
        report
    }
}

const GENERIC_TYPE_STOPWORDS: &[&str] = &[
    "Error", "Config", "State", "Status", "Report", "Result", "Options", "Summary", "Event",
    "Context", "Entry", "Record", "Metadata", "Client", "Server", "Handler", "Builder", "Parser",
    "Token", "Value", "Schema", "Version", "Header", "Metrics", "Target", "Filter", "Query",
    "Index", "Cache", "Store", "Node", "Edge", "Graph", "Command", "Input", "Output", "Request",
    "Response", "Message", "Model", "Block", "Window", "Label",
];

/// Exact groups up to this size emit every pair; larger groups emit a star.
const EXACT_CLIQUE_MAX_MEMBERS: usize = 4;
/// Cap on `report.matches` pairs contributed by one exact group.
const EXACT_MAX_PAIRS_PER_BUCKET: usize = 8;

/// Compute deterministic BLAKE3-based 64-bit hashes for all `width`-gram shingles.
///
/// Legacy API: the returned `HashSet` must never be iterated without sorting
/// ([`score_index`] sorts it). New code uses [`crate::intern::compute_shingles_tokens`].
pub fn compute_shingles(tokens: &[String], width: usize) -> HashSet<u64> {
    if tokens.len() < width || width == 0 {
        return HashSet::new();
    }
    let mut set = HashSet::with_capacity(tokens.len() - width + 1);
    for win in tokens.windows(width) {
        let mut hasher = blake3::Hasher::new();
        for tok in win {
            hasher.update(tok.as_bytes());
            hasher.update(&[0x1e]);
        }
        let hash = hasher.finalize();
        let bytes = hash.as_bytes();
        let val = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        set.insert(val);
    }
    set
}

/// Classify the exact-identity level of a pair from its hashes.
pub fn classify_exact(a: &CodeUnitRef, b: &CodeUnitRef) -> ExactMatchKind {
    if !a.strict_blake3.is_empty() && a.strict_blake3 == b.strict_blake3 {
        ExactMatchKind::ExactNormalizedAst
    } else if !a.literal_blake3.is_empty() && a.literal_blake3 == b.literal_blake3 {
        ExactMatchKind::LiteralParameterized
    } else if a.strict_blake3.is_empty() && !a.blake3.is_empty() && a.blake3 == b.blake3 {
        ExactMatchKind::ExactNormalizedAst
    } else {
        ExactMatchKind::NearClone
    }
}

/// Score with legacy `HashSet` shingles; converts to sorted sets and runs [`score_index_fast`].
pub fn score_index(
    units: &[CodeUnitRef],
    shingles: &[HashSet<u64>],
    type_repos: &BTreeMap<String, BTreeSet<String>>,
    files_indexed: usize,
    files_skipped_parse_error: usize,
    config: &AnalysisConfig,
) -> AnalysisReport {
    let sorted: Vec<Vec<u64>> = shingles
        .iter()
        .map(|set| {
            let mut v: Vec<u64> = set.iter().copied().collect();
            v.sort_unstable();
            v
        })
        .collect();
    score_index_fast(
        units,
        &sorted,
        type_repos,
        &[],
        files_indexed,
        files_skipped_parse_error,
        config,
    )
}

/// Two-tier scoring over sorted, deduplicated shingle sets (`shingles[i]` belongs to `units[i]`).
pub fn score_index_fast(
    units: &[CodeUnitRef],
    shingles: &[Vec<u64>],
    type_repos: &BTreeMap<String, BTreeSet<String>>,
    type_shapes: &[TypeShape],
    files_indexed: usize,
    files_skipped_parse_error: usize,
    config: &AnalysisConfig,
) -> AnalysisReport {
    let n = units.len().min(shingles.len());
    let ctx = Ctx {
        units: &units[..n],
        shingles: &shingles[..n],
        config,
    };
    let mut active: Vec<usize> = (0..n)
        .filter(|&i| config.test_policy.admits(units[i].is_test))
        .collect();
    // Every later stage (groups, Tier 2 nodes, candidate pairs, edges) follows this
    // order, so the input permutation of `units` cannot leak into the report.
    active.sort_by(|&a, &b| ctx.unit_order(a, b));

    let groups = ctx.exact_groups(&active);
    let mut ranked: Vec<(usize, CloneMatch)> = Vec::new();
    let mut edges: Vec<ClusterEdge> = Vec::new();
    for group in &groups {
        ctx.emit_exact_group(group, &mut ranked, &mut edges);
    }

    let nodes = ctx.tier2_nodes(&active, &groups);
    let candidates = if units.len() <= config.lsh_threshold_units {
        ctx.inverted_index_candidates(&nodes)
    } else {
        ctx.lsh_candidates(&nodes)
    };
    let verified: Vec<(CloneMatch, ClusterEdge)> = candidates
        .iter()
        .filter_map(|&(p, q)| ctx.verify_near(&nodes[p], &nodes[q]))
        .collect();
    for (m, e) in verified {
        edges.push(e);
        ranked.push((0, m));
    }

    ranked.sort_by(match_order);
    let mut matches: Vec<CloneMatch> = ranked.into_iter().map(|(_, m)| m).collect();
    if matches!(config.block_detection, BlockDetectionPolicy::Enabled { .. }) {
        matches = crate::blocks::filter_redundant_block_matches(matches);
    }
    matches.truncate(config.max_matches);

    AnalysisReport {
        schema_version: REPORT_SCHEMA_VERSION,
        files_indexed,
        files_skipped_parse_error,
        units_indexed: units.len(),
        matches,
        repeated_types: repeated_types(type_repos, config),
        clusters: build_seam_clusters(ctx.units, &groups, &edges),
        structural_type_clusters: build_structural_type_clusters(type_shapes, config.cross_repo),
    }
}

/// Tier 2 participant: an exact group (collapsed to its canonical member) or a singleton.
struct Node {
    rep: usize,
    members: Vec<usize>,
    /// `Some(repo)` when every member lives in the same repo.
    single_repo: Option<String>,
}

struct Ctx<'a> {
    units: &'a [CodeUnitRef],
    shingles: &'a [Vec<u64>],
    config: &'a AnalysisConfig,
}

impl Ctx<'_> {
    fn cross_ok(&self, a: usize, b: usize) -> bool {
        self.config.cross_repo == CrossRepoPolicy::IncludeSameRepo
            || self.units[a].repo != self.units[b].repo
    }

    fn unit_order(&self, a: usize, b: usize) -> Ordering {
        canonical_unit_order(&self.units[a], &self.units[b]).then_with(|| a.cmp(&b))
    }

    /// Connected components of units sharing a strict or literal (or legacy) hash
    /// within the same kind; each returned group has `>= 2` members sorted canonically.
    fn exact_groups(&self, active: &[usize]) -> Vec<Vec<usize>> {
        let mut dsu = DisjointSet::new(self.units.len());
        let mut first_by_key: BTreeMap<(UnitKind, u8, &str), usize> = BTreeMap::new();
        for &i in active {
            let u = &self.units[i];
            let legacy = u.strict_blake3.is_empty() && u.literal_blake3.is_empty();
            let keys = [
                (0u8, u.strict_blake3.as_str()),
                (1u8, u.literal_blake3.as_str()),
                (2u8, if legacy { u.blake3.as_str() } else { "" }),
            ];
            for (tag, key) in keys {
                if key.is_empty() {
                    continue;
                }
                match first_by_key.get(&(u.kind, tag, key)) {
                    Some(&first) => {
                        dsu.union(first, i);
                    }
                    None => {
                        first_by_key.insert((u.kind, tag, key), i);
                    }
                }
            }
        }

        let mut slot_by_root: BTreeMap<usize, usize> = BTreeMap::new();
        let mut groups: Vec<Vec<usize>> = Vec::new();
        for &i in active {
            let root = dsu.find(i);
            let slot = *slot_by_root.entry(root).or_insert_with(|| {
                groups.push(Vec::new());
                groups.len() - 1
            });
            groups[slot].push(i);
        }
        groups.retain(|g| g.len() >= 2);
        for g in &mut groups {
            g.sort_by(|&a, &b| self.unit_order(a, b));
        }
        groups
    }

    fn overlap(&self, a: usize, b: usize) -> (usize, f64, f64) {
        let (sa, sb) = (&self.shingles[a], &self.shingles[b]);
        let shared = sorted_intersection_count(sa, sb);
        let union = sa.len() + sb.len() - shared;
        if union == 0 {
            return (0, 1.0, 1.0);
        }
        let jaccard = shared as f64 / union as f64;
        let containment = shared as f64 / sa.len().min(sb.len()).max(1) as f64;
        (shared, jaccard, containment)
    }

    fn make_match(&self, a: usize, b: usize, shared: usize, jaccard: f64, containment: f64) -> CloneMatch {
        let (l, r) = if self.unit_order(a, b) == Ordering::Greater { (b, a) } else { (a, b) };
        CloneMatch {
            kind: self.units[l].kind,
            jaccard,
            containment,
            shared_shingles: shared,
            exact_ast_match: classify_exact(&self.units[l], &self.units[r]),
            left: self.units[l].clone(),
            right: self.units[r].clone(),
        }
    }

    /// Emit cluster edges (a star covering every member) and capped representative
    /// match pairs for one exact group.
    fn emit_exact_group(
        &self,
        group: &[usize],
        ranked: &mut Vec<(usize, CloneMatch)>,
        edges: &mut Vec<ClusterEdge>,
    ) {
        let Some((&canon, rest)) = group.split_first() else {
            return;
        };
        let alt = group
            .iter()
            .copied()
            .find(|&m| self.units[m].repo != self.units[canon].repo);
        if self.config.cross_repo == CrossRepoPolicy::CrossRepoOnly && alt.is_none() {
            return;
        }
        // Under CrossRepoOnly, members sharing the canonical's repo attach to `alt`.
        let star: Vec<(usize, usize)> = rest
            .iter()
            .filter_map(|&m| {
                if self.cross_ok(canon, m) {
                    Some((canon, m))
                } else {
                    alt.map(|a| (a, m))
                }
            })
            .collect();
        for &(a, b) in &star {
            let (_, jaccard, _) = self.overlap(a, b);
            edges.push(ClusterEdge {
                left: a,
                right: b,
                jaccard,
                exact_kind: classify_exact(&self.units[a], &self.units[b]),
            });
        }

        let pairs: Vec<(usize, usize)> = if group.len() <= EXACT_CLIQUE_MAX_MEMBERS {
            group
                .iter()
                .enumerate()
                .flat_map(|(pi, &a)| group[pi + 1..].iter().map(move |&b| (a, b)))
                .filter(|&(a, b)| self.cross_ok(a, b))
                .collect()
        } else {
            star
        };
        for (rank, (a, b)) in pairs.into_iter().take(EXACT_MAX_PAIRS_PER_BUCKET).enumerate() {
            let (shared, jaccard, containment) = self.overlap(a, b);
            ranked.push((rank, self.make_match(a, b, shared, jaccard, containment)));
        }
    }

    /// Canonical members of exact groups plus ungrouped active units, in unit order.
    fn tier2_nodes(&self, active: &[usize], groups: &[Vec<usize>]) -> Vec<Node> {
        let mut group_of_rep: BTreeMap<usize, usize> = BTreeMap::new();
        let mut grouped = vec![false; self.units.len()];
        for (gi, g) in groups.iter().enumerate() {
            for &m in g {
                grouped[m] = true;
            }
            if let Some(&canon) = g.first() {
                group_of_rep.insert(canon, gi);
            }
        }
        active
            .iter()
            .filter_map(|&i| {
                if self.shingles[i].is_empty() {
                    return None;
                }
                let members = match group_of_rep.get(&i) {
                    Some(&gi) => groups[gi].clone(),
                    None if grouped[i] => return None,
                    None => vec![i],
                };
                let repo = &self.units[i].repo;
                let single_repo = members
                    .iter()
                    .all(|&m| &self.units[m].repo == repo)
                    .then(|| repo.clone());
                Some(Node {
                    rep: i,
                    members,
                    single_repo,
                })
            })
            .collect()
    }

    /// Exact candidate pairs `(p, q)`, `p < q`, sharing `>= min_shared_shingles` shingles.
    fn inverted_index_candidates(&self, nodes: &[Node]) -> Vec<(usize, usize)> {
        let mut postings: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
        for (ni, node) in nodes.iter().enumerate() {
            for &h in &self.shingles[node.rep] {
                postings.entry(h).or_default().push(ni);
            }
        }
        let min_shared = self.config.min_shared_shingles.max(1);
        let mut counts = vec![0usize; nodes.len()];
        let mut touched: Vec<usize> = Vec::new();
        let mut out: Vec<(usize, usize)> = Vec::new();
        for (p, node) in nodes.iter().enumerate() {
            for h in &self.shingles[node.rep] {
                let Some(list) = postings.get(h) else { continue };
                let start = list.partition_point(|&q| q <= p);
                for &q in &list[start..] {
                    if counts[q] == 0 {
                        touched.push(q);
                    }
                    counts[q] += 1;
                }
            }
            touched.sort_unstable();
            for q in touched.drain(..) {
                if counts[q] >= min_shared {
                    out.push((p, q));
                }
                counts[q] = 0;
            }
        }
        out
    }

    /// MinHash/LSH candidate pairs `(p, q)`, `p < q`, sharing at least one band bucket.
    fn lsh_candidates(&self, nodes: &[Node]) -> Vec<(usize, usize)> {
        let mut entries: Vec<(u8, u64, usize)> = nodes
            .iter()
            .enumerate()
            .flat_map(|(ni, node)| {
                let sig = MinHashSignature::from_shingles(&self.shingles[node.rep]);
                lsh_band_keys(&sig).into_iter().map(move |(band, key)| (band, key, ni))
            })
            .collect();
        entries.sort_unstable();
        let mut out: Vec<(usize, usize)> = Vec::new();
        for run in entries.chunk_by(|x, y| x.0 == y.0 && x.1 == y.1) {
            for (pi, &(_, _, p)) in run.iter().enumerate() {
                out.extend(run[pi + 1..].iter().map(|&(_, _, q)| (p, q)));
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Pick concrete endpoints for a node pair honoring the cross-repo policy.
    fn endpoints(&self, p: &Node, q: &Node) -> Option<(usize, usize)> {
        if self.cross_ok(p.rep, q.rep) {
            return Some((p.rep, q.rep));
        }
        if let Some(&m) = q.members.iter().find(|&&m| self.cross_ok(p.rep, m)) {
            return Some((p.rep, m));
        }
        p.members
            .iter()
            .find(|&&m| self.cross_ok(m, q.rep))
            .map(|&m| (m, q.rep))
    }

    fn verify_near(&self, p: &Node, q: &Node) -> Option<(CloneMatch, ClusterEdge)> {
        if self.units[p.rep].kind != self.units[q.rep].kind {
            return None;
        }
        if self.config.cross_repo == CrossRepoPolicy::CrossRepoOnly
            && p.single_repo.is_some()
            && p.single_repo == q.single_repo
        {
            return None;
        }
        let (a, b) = self.endpoints(p, q)?;
        let (shared, jaccard, containment) = self.overlap(a, b);
        if shared < self.config.min_shared_shingles.max(1) {
            return None;
        }
        if jaccard < self.config.min_jaccard && containment < self.config.min_containment {
            return None;
        }
        let m = self.make_match(a, b, shared, jaccard, containment);
        let edge = ClusterEdge {
            left: a,
            right: b,
            jaccard,
            exact_kind: m.exact_ast_match,
        };
        Some((m, edge))
    }
}

/// Highest Jaccard, then containment, then per-group rank (so large exact groups
/// interleave with other seams instead of crowding them out), then canonical site order.
fn match_order(a: &(usize, CloneMatch), b: &(usize, CloneMatch)) -> Ordering {
    let (ra, ma) = a;
    let (rb, mb) = b;
    mb.jaccard
        .total_cmp(&ma.jaccard)
        .then_with(|| mb.containment.total_cmp(&ma.containment))
        .then_with(|| ra.cmp(rb))
        .then_with(|| canonical_unit_order(&ma.left, &mb.left))
        .then_with(|| canonical_unit_order(&ma.right, &mb.right))
}

fn repeated_types(
    type_repos: &BTreeMap<String, BTreeSet<String>>,
    config: &AnalysisConfig,
) -> Vec<RepeatedType> {
    let mut repeated: Vec<RepeatedType> = type_repos
        .iter()
        .filter(|(name, repos)| {
            repos.len() >= config.min_type_repos
                && name.len() >= 5
                && !GENERIC_TYPE_STOPWORDS.contains(&name.as_str())
        })
        .map(|(name, repos)| RepeatedType {
            name: name.clone(),
            repo_count: repos.len(),
            repos: repos.iter().cloned().collect(),
        })
        .collect();
    repeated.sort_by(|a, b| {
        b.repo_count
            .cmp(&a.repo_count)
            .then_with(|| a.name.cmp(&b.name))
    });
    repeated
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::{compute_shingles_tokens, mix64};

    fn tokens(seed: u64, len: usize) -> Vec<String> {
        (0..len as u64)
            .map(|i| format!("t{}", mix64(seed.wrapping_mul(1_000_003).wrapping_add(i)) % 512))
            .collect()
    }

    fn unit(repo: &str, symbol: &str, strict: &str, lines: usize) -> CodeUnitRef {
        CodeUnitRef {
            repo: repo.to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: UnitKind::Function,
            symbol: symbol.to_owned(),
            start_line: 1,
            end_line: lines,
            line_count: lines,
            token_count: 0,
            blake3: String::new(),
            strict_blake3: strict.to_owned(),
            literal_blake3: String::new(),
            is_test: false,
        }
    }

    #[derive(Default)]
    struct Fixture {
        units: Vec<CodeUnitRef>,
        shingles: Vec<Vec<u64>>,
    }

    impl Fixture {
        fn add(&mut self, u: CodeUnitRef, toks: &[String]) {
            self.shingles.push(compute_shingles_tokens(toks, 5));
            self.units.push(u);
        }

        fn score(&self, cfg: &AnalysisConfig) -> AnalysisReport {
            score_index_fast(&self.units, &self.shingles, &BTreeMap::new(), &[], 0, 0, cfg)
        }
    }

    fn strict_of(m: &CloneMatch) -> (&str, &str) {
        (m.left.strict_blake3.as_str(), m.right.strict_blake3.as_str())
    }

    #[test]
    fn twenty_five_copies_form_one_cluster_without_crowding_out_other_pairs() {
        let mut fx = Fixture::default();
        let big = tokens(1, 120);
        for r in 0..25 {
            fx.add(unit(&format!("r{r:02}"), "helper", "big", 30), &big);
        }
        let small = tokens(2, 120);
        fx.add(unit("x", "other", "pair", 30), &small);
        fx.add(unit("y", "other", "pair", 30), &small);

        let cfg = AnalysisConfig::default();
        assert!(cfg.max_shingle_doc_freq < 25);
        let report = fx.score(&cfg);

        let big_cluster = report
            .clusters
            .iter()
            .find(|c| c.members[0].strict_blake3 == "big")
            .expect("25-copy cluster");
        assert_eq!(big_cluster.member_count, 25);
        assert_eq!(big_cluster.repo_count, 25);
        assert_eq!(big_cluster.exact_kind, ExactMatchKind::ExactNormalizedAst);
        assert_eq!(report.clusters.len(), 2);

        let big_pairs = report.matches.iter().filter(|m| strict_of(m).0 == "big").count();
        assert_eq!(big_pairs, EXACT_MAX_PAIRS_PER_BUCKET);
        assert!(report.matches.iter().any(|m| strict_of(m) == ("pair", "pair")));

        // Even with a tiny match budget, the second seam is not crowded out.
        let tight = fx.score(&AnalysisConfig {
            max_matches: 2,
            ..Default::default()
        });
        assert_eq!(tight.matches.len(), 2);
        assert!(tight.matches.iter().any(|m| strict_of(m) == ("pair", "pair")));
        assert_eq!(tight.clusters[0].member_count, 25);
    }

    fn near_clone_fixture() -> Fixture {
        let mut fx = Fixture::default();
        for k in 0..10u64 {
            let base = tokens(100 + k, 200);
            let mut variant = base.clone();
            variant[100] = "MUTATED".to_owned();
            fx.add(unit(&format!("a{k}"), &format!("f{k}"), &format!("s{k}a"), 40), &base);
            fx.add(unit(&format!("b{k}"), &format!("f{k}"), &format!("s{k}b"), 40), &variant);
        }
        fx
    }

    #[test]
    fn lsh_path_finds_near_clones_beyond_threshold() {
        let fx = near_clone_fixture();
        let lsh_cfg = AnalysisConfig {
            lsh_threshold_units: 4,
            ..Default::default()
        };
        let lsh = fx.score(&lsh_cfg);
        assert_eq!(lsh.matches.len(), 10);
        for m in &lsh.matches {
            assert_eq!(m.exact_ast_match, ExactMatchKind::NearClone);
            assert_eq!(m.left.symbol, m.right.symbol);
            assert!(m.jaccard > 0.9, "jaccard {}", m.jaccard);
        }
        assert_eq!(lsh.clusters.len(), 10);

        // The exact inverted-index path agrees.
        let exact = fx.score(&AnalysisConfig::default());
        assert_eq!(
            serde_json::to_string(&exact.matches).ok(),
            serde_json::to_string(&lsh.matches).ok()
        );
    }

    #[test]
    fn roi_ranks_wide_large_seam_above_tiny_perfect_pair() {
        let mut fx = Fixture::default();
        let big = tokens(7, 300);
        for r in 0..5 {
            fx.add(unit(&format!("big{r}"), "big", "big", 80), &big);
        }
        let tiny = tokens(8, 40);
        fx.add(unit("t1", "tiny", "tiny", 10), &tiny);
        fx.add(unit("t2", "tiny", "tiny", 10), &tiny);
        let report = fx.score(&AnalysisConfig::default());
        assert_eq!(report.clusters.len(), 2);
        assert_eq!(report.clusters[0].member_count, 5);
        assert_eq!(report.clusters[0].duplicated_lines, 320);
        assert!((report.clusters[1].min_jaccard - 1.0).abs() < 1e-12);
        assert!(report.clusters[0].roi_score > report.clusters[1].roi_score);
    }

    #[test]
    fn exact_kind_classification() {
        let mut a = unit("a", "f", "s1", 10);
        let mut b = unit("b", "f", "s1", 10);
        assert_eq!(classify_exact(&a, &b), ExactMatchKind::ExactNormalizedAst);
        a.literal_blake3 = "L".to_owned();
        b.literal_blake3 = "L".to_owned();
        b.strict_blake3 = "s2".to_owned();
        assert_eq!(classify_exact(&a, &b), ExactMatchKind::LiteralParameterized);
        b.literal_blake3 = "M".to_owned();
        assert_eq!(classify_exact(&a, &b), ExactMatchKind::NearClone);

        let mut legacy_a = unit("a", "f", "", 10);
        let mut legacy_b = unit("b", "f", "", 10);
        legacy_a.blake3 = "h".to_owned();
        legacy_b.blake3 = "h".to_owned();
        assert_eq!(classify_exact(&legacy_a, &legacy_b), ExactMatchKind::ExactNormalizedAst);
        legacy_b.blake3 = "g".to_owned();
        assert_eq!(classify_exact(&legacy_a, &legacy_b), ExactMatchKind::NearClone);
    }

    #[test]
    fn literal_groups_and_near_clones_merge_without_tier2_duplicates() {
        let mut fx = Fixture::default();
        let body = tokens(3, 150);
        for (repo, strict) in [("a", "s1"), ("b", "s1"), ("c", "s2")] {
            let mut u = unit(repo, "f", strict, 20);
            u.literal_blake3 = "lit".to_owned();
            fx.add(u, &body);
        }
        let mut near = body.clone();
        near[75] = "DIFF".to_owned();
        fx.add(unit("d", "g", "s3", 20), &near);

        let report = fx.score(&AnalysisConfig::default());
        let kinds: Vec<ExactMatchKind> = report.matches.iter().map(|m| m.exact_ast_match).collect();
        // Clique of 3 (one strict pair, two literal pairs) + exactly one Tier 2 pair.
        assert_eq!(report.matches.len(), 4);
        assert_eq!(kinds.iter().filter(|k| **k == ExactMatchKind::ExactNormalizedAst).count(), 1);
        assert_eq!(kinds.iter().filter(|k| **k == ExactMatchKind::LiteralParameterized).count(), 2);
        assert_eq!(kinds.iter().filter(|k| **k == ExactMatchKind::NearClone).count(), 1);
        assert_eq!(report.clusters.len(), 1);
        assert_eq!(report.clusters[0].member_count, 4);
        assert_eq!(report.clusters[0].exact_kind, ExactMatchKind::NearClone);
    }

    #[test]
    fn test_policy_filters_units() {
        let mut fx = Fixture::default();
        let prod = tokens(4, 100);
        let test = tokens(5, 100);
        fx.add(unit("a", "p", "prod", 10), &prod);
        fx.add(unit("b", "p", "prod", 10), &prod);
        for repo in ["a", "b"] {
            let mut u = unit(repo, "t", "test", 10);
            u.is_test = true;
            fx.add(u, &test);
        }
        let run = |test_policy| {
            let report = fx.score(&AnalysisConfig {
                test_policy,
                ..Default::default()
            });
            report
                .matches
                .iter()
                .map(|m| m.left.strict_blake3.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(run(TestPolicy::ExcludeTests), vec!["prod"]);
        assert_eq!(run(TestPolicy::IncludeTests), vec!["prod", "test"]);
        assert_eq!(run(TestPolicy::TestsOnly), vec!["test"]);
    }

    #[test]
    fn cross_repo_only_rejects_single_repo_groups() {
        let mut fx = Fixture::default();
        let body = tokens(6, 100);
        fx.add(unit("a", "f", "same", 10), &body);
        fx.add(unit("a", "g", "same", 10), &body);
        let report = fx.score(&AnalysisConfig::default());
        assert!(report.matches.is_empty());
        assert!(report.clusters.is_empty());
    }

    #[test]
    fn repeated_runs_produce_identical_json() {
        let mut fx = near_clone_fixture();
        let big = tokens(9, 120);
        for r in 0..25 {
            fx.add(unit(&format!("r{r:02}"), "helper", "big", 30), &big);
        }
        let cfg = AnalysisConfig {
            lsh_threshold_units: 4,
            ..Default::default()
        };
        let first = serde_json::to_string(&fx.score(&cfg)).ok();
        assert!(first.is_some());
        for _ in 0..3 {
            assert_eq!(serde_json::to_string(&fx.score(&cfg)).ok(), first);
        }
    }

    #[test]
    fn report_json_without_new_fields_still_deserializes() {
        let json = r#"{"files_indexed":1,"files_skipped_parse_error":0,"units_indexed":0,
            "matches":[],"repeated_types":[]}"#;
        let report: Result<AnalysisReport, _> = serde_json::from_str(json);
        assert!(report.is_ok_and(|r| r.clusters.is_empty()));
    }

    #[test]
    fn v1_report_json_deserializes_as_schema_v1() {
        let json = r#"{"files_indexed":2,"files_skipped_parse_error":0,"units_indexed":2,
            "matches":[{"kind":"function","jaccard":1.0,"containment":1.0,"shared_shingles":12,
              "exact_ast_match":"exact-normalized-ast",
              "left":{"repo":"a","path":"src/lib.rs","kind":"function","symbol":"f",
                "start_line":1,"end_line":9,"line_count":9,"token_count":60,"blake3":"h"},
              "right":{"repo":"b","path":"src/lib.rs","kind":"function","symbol":"g",
                "start_line":1,"end_line":9,"line_count":9,"token_count":60,"blake3":"h"}}],
            "repeated_types":[]}"#;
        let report: AnalysisReport = match serde_json::from_str(json) {
            Ok(r) => r,
            Err(e) => panic!("v1 JSON must deserialize: {e}"),
        };
        assert_eq!(report.schema_version, 1);
        assert!(report.clusters.is_empty());
        assert!(report.structural_type_clusters.is_empty());
        let left = &report.matches[0].left;
        assert!(left.strict_blake3.is_empty() && left.literal_blake3.is_empty() && !left.is_test);
    }

    #[test]
    fn v1_compat_drops_literal_parameterized_tags() {
        let mut fx = Fixture::default();
        let body = tokens(3, 150);
        for (repo, strict) in [("a", "s1"), ("b", "s2")] {
            let mut u = unit(repo, "f", strict, 20);
            u.literal_blake3 = "lit".to_owned();
            fx.add(u, &body);
        }
        let report = fx.score(&AnalysisConfig::default());
        assert_eq!(report.schema_version, REPORT_SCHEMA_VERSION);
        let v2 = serde_json::to_string(&report).unwrap_or_default();
        assert!(v2.contains("\"literal-parameterized\""), "{v2}");

        let v1 = report.to_v1_compat();
        assert_eq!(v1.schema_version, 1);
        let json = serde_json::to_string(&v1).unwrap_or_default();
        assert!(json.contains("\"schema_version\":1"), "{json}");
        assert!(!json.contains("literal-parameterized"), "{json}");
        assert_eq!(v1.matches[0].exact_ast_match, ExactMatchKind::ExactNormalizedAst);
        assert_eq!(v1.clusters[0].exact_kind, ExactMatchKind::ExactNormalizedAst);
    }
}
