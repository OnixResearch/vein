//! Bounded-density seam clusters, earned-abstraction ROI ranking, boilerplate/mirror
//! classification, and language-scoped structural type clusters.
//!
//! # Seam communities
//!
//! Exact groups (shared `strict_blake3`/`literal_blake3`, plus exact-kind edges) are
//! tight cores that always stay together. Near-clone edges between cores never chain
//! transitively: cores agglomerate greedily over near-clone edges sorted by
//! `(jaccard desc, min canonical key asc, max canonical key asc)`, and two communities
//! merge only when
//!
//! * together they hold exactly two cores (one verified edge always pairs them), or
//! * at least half of their cross-core pairs carry a verified edge
//!   (`cross_edges * 2 >= |C1| * |C2|`), the average cross-edge Jaccard is at least
//!   [`MIN_COMMUNITY_AVG_JACCARD`], and the weakest cross edge is at least
//!   [`MIN_COMMUNITY_EDGE_JACCARD`].
//!
//! Canonical keys are ranks in [`canonical_unit_order`], so communities are a pure
//! function of the unit and edge *sets*.
//!
//! # Earned-abstraction ROI
//!
//! ```text
//! duplicated_lines = (member_count - 1) * avg_lines
//! safety_factor    = 1.5                 for ExactNormalizedAst
//!                    1.25                for LiteralParameterized
//!                    0.85 * avg_jaccard  for NearClone
//! spread_bonus     = 1 + 0.35 * (repo_count - 1) + 0.15 * (crate_count - 1)
//! category_factor  = 1.0 Logic, 0.20 TraitBoilerplate, 0.35 SyncedMirror
//! roi_score        = duplicated_lines * spread_bonus * safety_factor * category_factor
//! ```
//!
//! `crate_count` counts distinct `(repo, crate_prefix)` pairs, where the crate prefix is
//! the path before its `src/` segment (or the parent directory when there is none).
//! Clusters sort by `roi_score` desc, then `duplicated_lines` desc, then `id` asc.

use std::collections::{BTreeMap, BTreeSet};

use crate::index::{
    CodeUnitRef, CrossRepoPolicy, DepMatchScope, ExactMatchKind, SourceRole,
    spans_overlap_same_file,
};
use crate::lang::SourceLanguage;
use crate::normalize::{TypeDeclKind, UnitKind};
use crate::vein_shared::kind_strength;

/// Minimum average cross-edge Jaccard for merging communities beyond two cores.
pub const MIN_COMMUNITY_AVG_JACCARD: f64 = 0.45;
/// Minimum cross-edge Jaccard for merging communities beyond two cores.
pub const MIN_COMMUNITY_EDGE_JACCARD: f64 = 0.30;

/// Deterministic union-find with path compression and union by rank
/// (ties resolve to the smaller index as root).
#[derive(Debug, Clone)]
pub struct DisjointSet {
    parent: Vec<usize>,
    rank: Vec<u8>,
}

impl DisjointSet {
    pub fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }

    pub fn find(&mut self, x: usize) -> usize {
        let mut root = x;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        let mut cur = x;
        while self.parent[cur] != root {
            let next = self.parent[cur];
            self.parent[cur] = root;
            cur = next;
        }
        root
    }

    /// Merge the sets of `a` and `b`; returns the surviving root.
    pub fn union(&mut self, a: usize, b: usize) -> usize {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return ra;
        }
        let (root, child) = match self.rank[ra].cmp(&self.rank[rb]) {
            std::cmp::Ordering::Greater => (ra, rb),
            std::cmp::Ordering::Less => (rb, ra),
            std::cmp::Ordering::Equal => {
                let (r, c) = if ra < rb { (ra, rb) } else { (rb, ra) };
                self.rank[r] = self.rank[r].saturating_add(1);
                (r, c)
            }
        };
        self.parent[child] = root;
        root
    }
}

/// One verified similarity edge between two unit indices.
#[derive(Debug, Clone, Copy)]
pub struct ClusterEdge {
    pub left: usize,
    pub right: usize,
    pub jaccard: f64,
    pub exact_kind: ExactMatchKind,
}

/// Why a seam cluster exists: genuine duplicated logic, standard trait boilerplate,
/// a verbatim synced/vendored mirror, or first-party code re-implementing a dependency.
#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    serde::Serialize,
    serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum SeamCategory {
    #[default]
    Logic,
    /// Every member is a standard trait impl method (`Display::fmt`, `From::from`, ...)
    /// or a tiny Nickel predicate wrapper.
    TraitBoilerplate,
    /// Every member resides under the same synced-policy or vendored root in `>= 2` repos.
    SyncedMirror,
    /// At least one first-party unit matches at least one dependency unit: reuse the dependency.
    DependencyReuse,
}

impl SeamCategory {
    /// ROI multiplier applied on top of [`roi_score`].
    pub fn roi_multiplier(self) -> f64 {
        match self {
            Self::Logic => 1.0,
            Self::TraitBoilerplate => 0.20,
            Self::SyncedMirror => 0.35,
            Self::DependencyReuse => 1.35,
        }
    }
}

/// Symbol fragments of standard boilerplate trait impl methods
/// (symbols read `<Ty as Trait>::method`).
const TRAIT_BOILERPLATE_MARKERS: &[&str] = &[
    " as fmt::Display>::fmt",
    " as std::fmt::Display>::fmt",
    " as core::fmt::Display>::fmt",
    " as Display>::fmt",
    " as fmt::Debug>::fmt",
    " as std::fmt::Debug>::fmt",
    " as core::fmt::Debug>::fmt",
    " as Debug>::fmt",
    " as Error>::",
    " as std::error::Error>::",
    " as core::error::Error>::",
    " as Default>::default",
    " as std::default::Default>::default",
    " as From<",
    " as std::convert::From<",
    " as TryFrom<",
    " as std::convert::TryFrom<",
    " as PartialEq",
    " as PartialOrd",
    " as Ord>::",
    " as std::cmp::Ord>::",
    " as Hash>::hash",
    " as std::hash::Hash>::hash",
    " as Drop>::drop",
    " as Clone>::clone",
    " as Serialize>::serialize",
    " as serde::Serialize>::serialize",
    " as Deserialize<",
    " as serde::Deserialize<",
    " as AsyncRead>::",
    " as tokio::io::AsyncRead>::",
    " as futures_io::AsyncRead>::",
    " as AsyncWrite>::",
    " as tokio::io::AsyncWrite>::",
    " as futures_io::AsyncWrite>::",
    " as FromStr>::from_str",
    " as std::str::FromStr>::from_str",
    " as core::str::FromStr>::from_str",
    " as Deref>::deref",
    " as std::ops::Deref>::deref",
    " as core::ops::Deref>::deref",
    " as AsRef<",
    " as std::convert::AsRef<",
    " as core::convert::AsRef<",
];

/// Largest Nickel unit (in normalized tokens) treated as a predicate wrapper such as
/// `std.contract.from_predicate (fun x => std.array.elem x [...])`.
const NICKEL_WRAPPER_MAX_TOKENS: usize = 25;

/// Largest Lean generated metadata binding (e.g. `*_meta : ObligationMeta`) treated as
/// boilerplate rather than an earned-abstraction seam.
const LEAN_META_BOILERPLATE_MAX_TOKENS: usize = 45;

/// Lean 4 boilerplate typeclass instance prefixes.
const LEAN_BOILERPLATE_INSTANCE_PREFIXES: &[&str] = &[
    "instance_Repr",
    "instance_BEq",
    "instance_ToString",
    "instance_Inhabited",
    "instance_DecidableEq",
    "instance_Hashable",
];

/// Directory names whose contents are synced or vendored copies of another repo.
pub const SYNCED_MIRROR_ROOTS: &[&str] = &["cairn-policy", "vendor", ".cairn", "third_party"];

fn is_lean_boilerplate_member(m: &CodeUnitRef) -> bool {
    if SourceLanguage::from_path(&m.path) != Some(SourceLanguage::Lean) {
        return false;
    }
    let leaf = m.symbol.rsplit("::").next().unwrap_or(&m.symbol);
    LEAN_BOILERPLATE_INSTANCE_PREFIXES
        .iter()
        .any(|prefix| leaf.starts_with(prefix))
        || (leaf.ends_with("_meta") && m.token_count <= LEAN_META_BOILERPLATE_MAX_TOKENS)
}

fn is_boilerplate_member(m: &CodeUnitRef) -> bool {
    TRAIT_BOILERPLATE_MARKERS
        .iter()
        .any(|marker| m.symbol.contains(marker))
        || (SourceLanguage::from_path(&m.path) == Some(SourceLanguage::Nickel)
            && m.token_count <= NICKEL_WRAPPER_MAX_TOKENS)
        || is_lean_boilerplate_member(m)
}

/// Returns the synced mirror root directory segment containing `path`, if any.
///
/// Only directory segments (not the final file name) are matched, so `src/vendor.rs`
/// returns `None` while `cairn-policy/default.ncl`, `a/vendor/x/lib.rs`, and
/// `cairn-policy\shared-policy-fields.ncl` return `Some(...)`.
pub fn synced_mirror_root(path: &str) -> Option<&'static str> {
    let mut segments = path.split(['/', '\\']);
    let _file_name = segments.next_back()?;
    segments.find_map(|seg| SYNCED_MIRROR_ROOTS.iter().copied().find(|&root| root == seg))
}

/// Deterministic category of a cluster with canonically sorted `members`.
pub fn classify_seam(members: &[CodeUnitRef]) -> SeamCategory {
    if !members.is_empty() && members.iter().all(is_boilerplate_member) {
        return SeamCategory::TraitBoilerplate;
    }
    let repos = members
        .iter()
        .map(|m| m.repo.as_str())
        .collect::<BTreeSet<_>>();
    if let Some(first) = members.first()
        && let Some(first_root) = synced_mirror_root(&first.path)
        && members.len() >= 2
        && repos.len() >= 2
        && members
            .iter()
            .all(|m| synced_mirror_root(&m.path) == Some(first_root))
    {
        return SeamCategory::SyncedMirror;
    }
    let has_first_party = members.iter().any(|m| m.role.is_first_party());
    let has_dep = members.iter().any(|m| m.role.is_dependency());
    if has_first_party && has_dep {
        return SeamCategory::DependencyReuse;
    }
    SeamCategory::Logic
}

/// One bounded-density community of duplicated code units: one earned-abstraction seam.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct SeamCluster {
    /// First 16 hex chars of BLAKE3 over the sorted member keys.
    pub id: String,
    pub kind: UnitKind,
    /// Weakest edge kind in the component.
    pub exact_kind: ExactMatchKind,
    pub member_count: usize,
    pub repo_count: usize,
    pub crate_count: usize,
    pub avg_lines: usize,
    /// `(member_count - 1) * avg_lines`.
    pub duplicated_lines: usize,
    pub min_jaccard: f64,
    pub avg_jaccard: f64,
    /// [`roi_score`] times [`SeamCategory::roi_multiplier`].
    pub roi_score: f64,
    pub members: Vec<CodeUnitRef>,
    #[serde(default)]
    pub category: SeamCategory,
}

/// Earned-abstraction ROI score (see module docs).
pub fn roi_score(
    exact_kind: ExactMatchKind,
    avg_jaccard: f64,
    duplicated_lines: usize,
    repo_count: usize,
    crate_count: usize,
) -> f64 {
    let safety_factor = match exact_kind {
        ExactMatchKind::ExactNormalizedAst => 1.5,
        ExactMatchKind::LiteralParameterized => 1.25,
        ExactMatchKind::NearClone => 0.85 * avg_jaccard,
    };
    let spread_bonus = 1.0
        + 0.35 * repo_count.saturating_sub(1) as f64
        + 0.15 * crate_count.saturating_sub(1) as f64;
    duplicated_lines as f64 * spread_bonus * safety_factor
}

/// Crate prefix of a repo-relative path: everything before the `src/` segment,
/// or the parent directory when the path has no `src/` segment.
pub fn crate_prefix(path: &str) -> &str {
    if path.starts_with("src/") {
        return "";
    }
    if let Some(pos) = path.find("/src/") {
        return &path[..pos];
    }
    path.rfind('/').map_or("", |pos| &path[..pos])
}

fn member_order(a: &CodeUnitRef, b: &CodeUnitRef) -> std::cmp::Ordering {
    a.repo
        .cmp(&b.repo)
        .then_with(|| a.path.cmp(&b.path))
        .then_with(|| a.start_line.cmp(&b.start_line))
        .then_with(|| a.symbol.cmp(&b.symbol))
}

/// Total, content-only order over unit metadata: provenance role first (so
/// `FirstParty` always leads mixed clusters/matches ahead of `"dep:..."`), then
/// site (`repo`, `path`, `start_line`, `symbol`), then every remaining field.
/// Units comparing `Equal` are indistinguishable in any report, so sorting by
/// this key erases input order.
pub(crate) fn canonical_unit_order(a: &CodeUnitRef, b: &CodeUnitRef) -> std::cmp::Ordering {
    a.role
        .cmp(&b.role)
        .then_with(|| member_order(a, b))
        .then_with(|| a.kind.cmp(&b.kind))
        .then_with(|| a.end_line.cmp(&b.end_line))
        .then_with(|| a.line_count.cmp(&b.line_count))
        .then_with(|| a.token_count.cmp(&b.token_count))
        .then_with(|| a.strict_blake3.cmp(&b.strict_blake3))
        .then_with(|| a.literal_blake3.cmp(&b.literal_blake3))
        .then_with(|| a.blake3.cmp(&b.blake3))
        .then_with(|| a.is_test.cmp(&b.is_test))
        .then_with(|| a.visibility.cmp(&b.visibility))
        .then_with(|| a.package_name.cmp(&b.package_name))
}

/// Group units into bounded-density seam communities (see module docs), suppressing
/// overlapping/nested same-file spans by default.
///
/// `groups` are exact-equivalence buckets whose members are always merged;
/// `edges` are verified pairs. Only communities containing at least one edge are emitted,
/// with statistics over the edges inside the community.
pub fn build_seam_clusters(
    units: &[CodeUnitRef],
    groups: &[Vec<usize>],
    edges: &[ClusterEdge],
) -> Vec<SeamCluster> {
    build_seam_clusters_with_policy(units, groups, edges, false)
}

/// Like [`build_seam_clusters`], with explicit control over whether overlapping or nested
/// line spans in the same `(repo, path)` file may join the same community.
pub fn build_seam_clusters_with_policy(
    units: &[CodeUnitRef],
    groups: &[Vec<usize>],
    edges: &[ClusterEdge],
    allow_nested_same_file_seams: bool,
) -> Vec<SeamCluster> {
    let n = units.len();
    // Canonical key of each unit: its rank in content order, so no stage below can
    // observe the input permutation.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| canonical_unit_order(&units[a], &units[b]).then_with(|| a.cmp(&b)));
    let mut rank = vec![0usize; n];
    for (r, &i) in order.iter().enumerate() {
        rank[i] = r;
    }

    let valid_edges: Vec<ClusterEdge> = if allow_nested_same_file_seams {
        edges.to_vec()
    } else {
        edges
            .iter()
            .copied()
            .filter(|e| !spans_overlap_same_file(&units[e.left], &units[e.right]))
            .collect()
    };

    // Tight cores: exact groups and exact-kind edges (hash identity is transitive).
    let mut cores = DisjointSet::new(n);
    for group in groups {
        if let Some((&first, rest)) = group.split_first() {
            for &m in rest {
                if allow_nested_same_file_seams || !spans_overlap_same_file(&units[first], &units[m])
                {
                    cores.union(first, m);
                }
            }
        }
    }
    for e in valid_edges
        .iter()
        .filter(|e| e.exact_kind != ExactMatchKind::NearClone)
    {
        cores.union(e.left, e.right);
    }

    // Nodes are cores touched by an edge, identified by their minimum member rank.
    let mut node_of_root: BTreeMap<usize, usize> = BTreeMap::new();
    for e in &valid_edges {
        node_of_root.insert(cores.find(e.left), usize::MAX);
        node_of_root.insert(cores.find(e.right), usize::MAX);
    }
    let mut node_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut root_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (idx, &unit_rank) in rank.iter().enumerate() {
        let root = cores.find(idx);
        if let Some(key) = node_of_root.get_mut(&root) {
            *key = (*key).min(unit_rank);
            root_members.entry(root).or_default().push(idx);
        }
    }
    for (root, members) in root_members {
        if let Some(&key) = node_of_root.get(&root) {
            node_members.insert(key, members);
        }
    }
    let node_of = |cores: &mut DisjointSet, idx: usize| node_of_root.get(&cores.find(idx)).copied();

    // Strongest near-clone edge per node pair, plus a sorted adjacency list per node.
    let mut pair_jaccard: BTreeMap<(usize, usize), f64> = BTreeMap::new();
    for e in &valid_edges {
        let (Some(a), Some(b)) = (node_of(&mut cores, e.left), node_of(&mut cores, e.right)) else {
            continue;
        };
        if a == b {
            continue;
        }
        let entry = pair_jaccard
            .entry((a.min(b), a.max(b)))
            .or_insert(e.jaccard);
        *entry = entry.max(e.jaccard);
    }
    let mut neighbors: BTreeMap<usize, Vec<(usize, f64)>> = BTreeMap::new();
    for (&(a, b), &j) in &pair_jaccard {
        neighbors.entry(a).or_default().push((b, j));
        neighbors.entry(b).or_default().push((a, j));
    }
    for list in neighbors.values_mut() {
        list.sort_by_key(|&(v, _)| v);
    }

    // Greedy bounded-density agglomeration over strongest-first near-clone edges.
    let mut candidates: Vec<(usize, usize, f64)> =
        pair_jaccard.iter().map(|(&(a, b), &j)| (a, b, j)).collect();
    candidates.sort_by(|x, y| {
        y.2.total_cmp(&x.2)
            .then_with(|| x.0.cmp(&y.0))
            .then_with(|| x.1.cmp(&y.1))
    });
    let mut communities = DisjointSet::new(n);
    let mut community_nodes: BTreeMap<usize, Vec<usize>> =
        node_members.keys().map(|&k| (k, vec![k])).collect();
    let merge_ctx = MergeCtx {
        neighbors: &neighbors,
        node_members: &node_members,
        units,
        allow_nested_same_file_seams,
    };
    for (a, b, _) in candidates {
        let (ca, cb) = (communities.find(a), communities.find(b));
        if ca == cb {
            continue;
        }
        let (Some(na), Some(nb)) = (community_nodes.remove(&ca), community_nodes.remove(&cb))
        else {
            continue;
        };
        let ((big_root, mut big), (small_root, small)) = if na.len() >= nb.len() {
            ((ca, na), (cb, nb))
        } else {
            ((cb, nb), (ca, na))
        };
        if can_merge(&big, &small, big_root, &merge_ctx, &mut communities) {
            let root = communities.union(big_root, small_root);
            big.extend(small);
            community_nodes.insert(root, big);
        } else {
            community_nodes.insert(small_root, small);
            community_nodes.insert(big_root, big);
        }
    }

    // Community -> (edge jaccards inside it, weakest kind).
    let mut stats: BTreeMap<usize, (Vec<f64>, ExactMatchKind)> = BTreeMap::new();
    for e in &valid_edges {
        let (Some(a), Some(b)) = (node_of(&mut cores, e.left), node_of(&mut cores, e.right)) else {
            continue;
        };
        let community = communities.find(a);
        if community != communities.find(b) {
            continue;
        }
        let entry = stats
            .entry(community)
            .or_insert_with(|| (Vec::new(), ExactMatchKind::ExactNormalizedAst));
        entry.0.push(e.jaccard);
        if kind_strength(e.exact_kind) < kind_strength(entry.1) {
            entry.1 = e.exact_kind;
        }
    }

    let mut clusters: Vec<SeamCluster> = community_nodes
        .into_iter()
        .filter_map(|(root, nodes)| {
            let (jaccards, exact_kind) = stats.remove(&root)?;
            let mut idxs: Vec<usize> = nodes
                .iter()
                .filter_map(|k| node_members.get(k))
                .flatten()
                .copied()
                .collect();
            if !allow_nested_same_file_seams {
                idxs.sort_by(|&a, &b| {
                    units[b]
                        .line_count
                        .cmp(&units[a].line_count)
                        .then_with(|| canonical_unit_order(&units[a], &units[b]))
                        .then_with(|| a.cmp(&b))
                });
                let mut disjoint = Vec::with_capacity(idxs.len());
                for idx in idxs {
                    if disjoint
                        .iter()
                        .all(|&k| !spans_overlap_same_file(&units[k], &units[idx]))
                    {
                        disjoint.push(idx);
                    }
                }
                if disjoint.len() < 2 {
                    return None;
                }
                idxs = disjoint;
            }
            Some(make_cluster(units, &idxs, &jaccards, exact_kind))
        })
        .collect();
    clusters.sort_by(|a, b| {
        b.roi_score
            .total_cmp(&a.roi_score)
            .then_with(|| b.duplicated_lines.cmp(&a.duplicated_lines))
            .then_with(|| a.id.cmp(&b.id))
    });
    clusters
}

struct MergeCtx<'a> {
    neighbors: &'a BTreeMap<usize, Vec<(usize, f64)>>,
    node_members: &'a BTreeMap<usize, Vec<usize>>,
    units: &'a [CodeUnitRef],
    allow_nested_same_file_seams: bool,
}

fn communities_overlap_same_file(
    big: &[usize],
    small: &[usize],
    node_members: &BTreeMap<usize, Vec<usize>>,
    units: &[CodeUnitRef],
) -> bool {
    for bn in big {
        let Some(b_idxs) = node_members.get(bn) else {
            continue;
        };
        for sn in small {
            let Some(s_idxs) = node_members.get(sn) else {
                continue;
            };
            for &bi in b_idxs {
                for &si in s_idxs {
                    if spans_overlap_same_file(&units[bi], &units[si]) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Whether communities `big` and `small` (node keys; `big` rooted at `big_root`) may merge.
fn can_merge(
    big: &[usize],
    small: &[usize],
    big_root: usize,
    ctx: &MergeCtx<'_>,
    communities: &mut DisjointSet,
) -> bool {
    if !ctx.allow_nested_same_file_seams
        && communities_overlap_same_file(big, small, ctx.node_members, ctx.units)
    {
        return false;
    }
    if big.len() + small.len() <= 2 {
        return true;
    }
    let (mut cross, mut sum, mut min) = (0usize, 0.0f64, f64::INFINITY);
    for u in small {
        for &(v, j) in ctx.neighbors.get(u).map_or(&[][..], Vec::as_slice) {
            if communities.find(v) == big_root {
                cross += 1;
                sum += j;
                min = min.min(j);
            }
        }
    }
    cross > 0
        && cross * 2 >= big.len() * small.len()
        && sum / cross as f64 >= MIN_COMMUNITY_AVG_JACCARD
        && min >= MIN_COMMUNITY_EDGE_JACCARD
}

fn make_cluster(
    units: &[CodeUnitRef],
    idxs: &[usize],
    jaccards: &[f64],
    exact_kind: ExactMatchKind,
) -> SeamCluster {
    let mut members: Vec<CodeUnitRef> = idxs.iter().map(|&i| units[i].clone()).collect();
    members.sort_by(canonical_unit_order);
    // Float sums depend on order; sort so `avg_jaccard` is independent of edge order.
    let mut jaccards = jaccards.to_vec();
    jaccards.sort_by(f64::total_cmp);

    let mut hasher = blake3::Hasher::new();
    for m in &members {
        hasher.update(m.repo.as_bytes());
        hasher.update(&[0x1f]);
        hasher.update(m.path.as_bytes());
        hasher.update(&[0x1f]);
        hasher.update(m.start_line.to_string().as_bytes());
        hasher.update(&[0x1f]);
        hasher.update(m.symbol.as_bytes());
        hasher.update(&[0x1e]);
    }
    let id: String = hasher.finalize().to_hex().chars().take(16).collect();

    let member_count = members.len();
    let repo_count = members
        .iter()
        .map(|m| m.repo.as_str())
        .collect::<BTreeSet<_>>()
        .len();
    let crate_count = members
        .iter()
        .map(|m| (m.repo.as_str(), crate_prefix(&m.path)))
        .collect::<BTreeSet<_>>()
        .len();
    let total_lines: usize = members.iter().map(|m| m.line_count).sum();
    let avg_lines = total_lines / member_count.max(1);
    let duplicated_lines = member_count.saturating_sub(1) * avg_lines;
    let min_jaccard = jaccards.iter().copied().fold(f64::INFINITY, f64::min);
    let min_jaccard = if min_jaccard.is_finite() {
        min_jaccard
    } else {
        0.0
    };
    let avg_jaccard = jaccards.iter().sum::<f64>() / jaccards.len().max(1) as f64;
    let kind = members.first().map_or(UnitKind::Function, |m| m.kind);
    let category = classify_seam(&members);
    let roi = roi_score(
        exact_kind,
        avg_jaccard,
        duplicated_lines,
        repo_count,
        crate_count,
    ) * category.roi_multiplier();

    SeamCluster {
        id,
        kind,
        exact_kind,
        member_count,
        repo_count,
        crate_count,
        avg_lines,
        duplicated_lines,
        min_jaccard,
        avg_jaccard,
        roi_score: roi,
        members,
        category,
    }
}

/// One declared type with a structural shape hash, as input to
/// [`build_structural_type_clusters`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct TypeShape {
    pub repo: String,
    pub path: String,
    pub name: String,
    pub line: usize,
    pub kind: TypeDeclKind,
    /// Hash of the name-independent structure (field/variant types and order).
    pub shape_blake3: String,
    pub canonical_signature: String,
    /// Number of fields (structs), variants (enums), or items (traits).
    pub field_count: usize,
    pub serde_attrs: Vec<String>,
    /// Source language; `None` when unknown (legacy input).
    #[serde(default)]
    pub language: Option<SourceLanguage>,
    #[serde(default)]
    pub role: SourceRole,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct TypeMemberRef {
    pub repo: String,
    pub path: String,
    pub name: String,
    pub line: usize,
    pub serde_attrs: Vec<String>,
    #[serde(default)]
    pub role: SourceRole,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct StructuralTypeCluster {
    pub shape_blake3: String,
    pub kind: TypeDeclKind,
    pub canonical_signature: String,
    pub member_count: usize,
    pub repo_count: usize,
    pub members: Vec<TypeMemberRef>,
    /// Source language shared by every member; `None` when unknown (legacy input).
    #[serde(default)]
    pub language: Option<SourceLanguage>,
}

pub(crate) fn type_kind_rank(kind: TypeDeclKind) -> u8 {
    match kind {
        TypeDeclKind::Struct => 0,
        TypeDeclKind::Enum => 1,
        TypeDeclKind::Trait => 2,
    }
}

/// Group types with identical `(language, kind, shape_blake3)` into clusters of `>= 2`
/// members, so a Rust struct never clusters with a same-shaped Nickel record.
///
/// Trivial shapes (fewer than 2 fields/variants and no serde attributes) are skipped.
/// Under [`CrossRepoPolicy::CrossRepoOnly`] a cluster must span at least two repos.
/// Sorted by `member_count` desc, `repo_count` desc, `shape_blake3` asc, then language
/// and kind.
pub fn build_structural_type_clusters(
    shapes: &[TypeShape],
    cross_repo: CrossRepoPolicy,
) -> Vec<StructuralTypeCluster> {
    build_structural_type_clusters_with_scope(shapes, cross_repo, DepMatchScope::FirstPartyVsDeps)
}

/// Like [`build_structural_type_clusters`], honoring [`DepMatchScope`]: under
/// [`DepMatchScope::FirstPartyVsDeps`], dependency-only type clusters are omitted.
pub fn build_structural_type_clusters_with_scope(
    shapes: &[TypeShape],
    cross_repo: CrossRepoPolicy,
    dep_match_scope: DepMatchScope,
) -> Vec<StructuralTypeCluster> {
    type BucketKey<'a> = (Option<SourceLanguage>, u8, &'a str);
    let mut buckets: BTreeMap<BucketKey<'_>, Vec<&TypeShape>> = BTreeMap::new();
    for s in shapes {
        if s.shape_blake3.is_empty() || (s.field_count < 2 && s.serde_attrs.is_empty()) {
            continue;
        }
        buckets
            .entry((s.language, type_kind_rank(s.kind), s.shape_blake3.as_str()))
            .or_default()
            .push(s);
    }

    let mut clusters: Vec<StructuralTypeCluster> = buckets
        .into_values()
        .filter_map(|mut group| {
            if group.len() < 2 {
                return None;
            }
            if dep_match_scope == DepMatchScope::FirstPartyVsDeps
                && !group.iter().any(|s| s.role.is_first_party())
            {
                return None;
            }
            group.sort_by(|a, b| {
                a.role
                    .cmp(&b.role)
                    .then_with(|| a.repo.cmp(&b.repo))
                    .then_with(|| a.path.cmp(&b.path))
                    .then_with(|| a.line.cmp(&b.line))
                    .then_with(|| a.name.cmp(&b.name))
            });
            let repo_count = group
                .iter()
                .map(|s| s.repo.as_str())
                .collect::<BTreeSet<_>>()
                .len();
            if cross_repo == CrossRepoPolicy::CrossRepoOnly && repo_count < 2 {
                return None;
            }
            let first = group.first()?;
            Some(StructuralTypeCluster {
                shape_blake3: first.shape_blake3.clone(),
                kind: first.kind,
                canonical_signature: first.canonical_signature.clone(),
                member_count: group.len(),
                repo_count,
                members: group
                    .iter()
                    .map(|s| TypeMemberRef {
                        repo: s.repo.clone(),
                        path: s.path.clone(),
                        name: s.name.clone(),
                        line: s.line,
                        serde_attrs: s.serde_attrs.clone(),
                        role: s.role,
                    })
                    .collect(),
                language: first.language,
            })
        })
        .collect();
    clusters.sort_by(|a, b| {
        b.member_count
            .cmp(&a.member_count)
            .then_with(|| b.repo_count.cmp(&a.repo_count))
            .then_with(|| a.shape_blake3.cmp(&b.shape_blake3))
            .then_with(|| a.language.cmp(&b.language))
            .then_with(|| type_kind_rank(a.kind).cmp(&type_kind_rank(b.kind)))
    });
    clusters
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(repo: &str, path: &str, symbol: &str, lines: usize) -> CodeUnitRef {
        CodeUnitRef {
            repo: repo.to_owned(),
            path: path.to_owned(),
            kind: UnitKind::Function,
            symbol: symbol.to_owned(),
            start_line: 1,
            end_line: lines,
            line_count: lines,
            token_count: lines * 10,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: SourceRole::FirstParty,
            visibility: Default::default(),
            package_name: None,
        }
    }

    #[test]
    fn disjoint_set_merges_transitively() {
        let mut d = DisjointSet::new(5);
        d.union(0, 1);
        d.union(3, 4);
        d.union(1, 4);
        assert_eq!(d.find(0), d.find(3));
        assert_ne!(d.find(0), d.find(2));
    }

    #[test]
    fn roi_formula_matches_documented_constants() {
        // 2 repos, 3 crates: spread = 1 + 0.35 + 0.30 = 1.65
        let exact = roi_score(ExactMatchKind::ExactNormalizedAst, 1.0, 100, 2, 3);
        assert!((exact - 100.0 * 1.65 * 1.5).abs() < 1e-9);
        let lit = roi_score(ExactMatchKind::LiteralParameterized, 1.0, 100, 1, 1);
        assert!((lit - 125.0).abs() < 1e-9);
        let near = roi_score(ExactMatchKind::NearClone, 0.8, 100, 1, 1);
        assert!((near - 100.0 * 0.85 * 0.8).abs() < 1e-9);
    }

    #[test]
    fn crate_prefix_splits_at_src_segment() {
        assert_eq!(crate_prefix("src/lib.rs"), "");
        assert_eq!(crate_prefix("crates/a/src/x/y.rs"), "crates/a");
        assert_eq!(crate_prefix("tests/it.rs"), "tests");
        assert_eq!(crate_prefix("build.rs"), "");
        assert_eq!(crate_prefix("mysrc/lib.rs"), "mysrc");
    }

    #[test]
    fn clusters_rank_wide_large_seam_above_tiny_perfect_pair() {
        let mut units = Vec::new();
        for r in 0..5 {
            units.push(unit(&format!("big-{r}"), "src/lib.rs", "big", 80));
        }
        units.push(unit("tiny-a", "src/lib.rs", "tiny", 10));
        units.push(unit("tiny-b", "src/lib.rs", "tiny", 10));
        let groups = vec![vec![0, 1, 2, 3, 4], vec![5, 6]];
        let mut edges: Vec<ClusterEdge> = (1..5)
            .map(|m| ClusterEdge {
                left: 0,
                right: m,
                jaccard: 1.0,
                exact_kind: ExactMatchKind::ExactNormalizedAst,
            })
            .collect();
        edges.push(ClusterEdge {
            left: 5,
            right: 6,
            jaccard: 1.0,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
        });
        let clusters = build_seam_clusters(&units, &groups, &edges);
        assert_eq!(clusters.len(), 2);
        assert_eq!(clusters[0].member_count, 5);
        assert_eq!(clusters[0].duplicated_lines, 320);
        assert_eq!(clusters[0].repo_count, 5);
        assert_eq!(clusters[0].crate_count, 5);
        assert_eq!(clusters[1].duplicated_lines, 10);
        assert!(clusters[0].roi_score > clusters[1].roi_score);
        assert_eq!(clusters[0].id.len(), 16);
    }

    #[test]
    fn components_without_edges_are_not_emitted() {
        let units = vec![
            unit("a", "src/x.rs", "f", 10),
            unit("a", "src/y.rs", "g", 10),
        ];
        assert!(build_seam_clusters(&units, &[vec![0, 1]], &[]).is_empty());
    }

    fn shape(repo: &str, name: &str, hash: &str, fields: usize, serde: &[&str]) -> TypeShape {
        TypeShape {
            repo: repo.to_owned(),
            path: "src/types.rs".to_owned(),
            name: name.to_owned(),
            line: 3,
            kind: TypeDeclKind::Struct,
            shape_blake3: hash.to_owned(),
            canonical_signature: "struct { u64, String }".to_owned(),
            field_count: fields,
            serde_attrs: serde.iter().map(|s| (*s).to_owned()).collect(),
            language: None,
            role: SourceRole::FirstParty,
        }
    }

    #[test]
    fn structural_type_clusters_respect_triviality_and_cross_repo() {
        let shapes = vec![
            shape("a", "UserId", "h1", 2, &[]),
            shape("b", "AccountId", "h1", 2, &[]),
            shape("c", "Ident", "h1", 2, &[]),
            // Trivial newtype: skipped.
            shape("a", "Wrap", "h2", 1, &[]),
            shape("b", "Wrapper", "h2", 1, &[]),
            // Single field but serde-annotated: kept.
            shape("a", "Cfg", "h3", 1, &["rename_all = \"kebab-case\""]),
            shape("b", "Conf", "h3", 1, &["rename_all = \"kebab-case\""]),
            // Same repo only.
            shape("z", "P", "h4", 3, &[]),
            shape("z", "Q", "h4", 3, &[]),
        ];
        let cross = build_structural_type_clusters(&shapes, CrossRepoPolicy::CrossRepoOnly);
        let hashes: Vec<&str> = cross.iter().map(|c| c.shape_blake3.as_str()).collect();
        assert_eq!(hashes, vec!["h1", "h3"]);
        assert_eq!(cross[0].member_count, 3);
        assert_eq!(cross[0].members[0].name, "UserId");

        let same = build_structural_type_clusters(&shapes, CrossRepoPolicy::IncludeSameRepo);
        let hashes: Vec<&str> = same.iter().map(|c| c.shape_blake3.as_str()).collect();
        assert_eq!(hashes, vec!["h1", "h3", "h4"]);
    }

    #[test]
    fn structural_type_clusters_never_mix_languages() {
        let lang = |mut s: TypeShape, l: SourceLanguage| {
            s.language = Some(l);
            s
        };
        let shapes = vec![
            lang(shape("rust", "Pair", "kv", 2, &[]), SourceLanguage::Rust),
            lang(
                shape("ncl-a", "EnvVar", "kv", 2, &[]),
                SourceLanguage::Nickel,
            ),
            lang(
                shape("ncl-b", "EnvVar", "kv", 2, &[]),
                SourceLanguage::Nickel,
            ),
        ];
        let clusters = build_structural_type_clusters(&shapes, CrossRepoPolicy::CrossRepoOnly);
        assert_eq!(clusters.len(), 1, "{clusters:?}");
        assert_eq!(clusters[0].language, Some(SourceLanguage::Nickel));
        assert_eq!(clusters[0].member_count, 2);
        assert!(clusters[0].members.iter().all(|m| m.name == "EnvVar"));
    }

    fn near(left: usize, right: usize, jaccard: f64) -> ClusterEdge {
        ClusterEdge {
            left,
            right,
            jaccard,
            exact_kind: ExactMatchKind::NearClone,
        }
    }

    /// Clusters of `units`/`edges`, and of the same input with unit indices and edge
    /// order reversed, serialized to JSON.
    fn clusters_both_orders(
        units: &[CodeUnitRef],
        edges: &[ClusterEdge],
    ) -> (Vec<SeamCluster>, String, String) {
        let forward = build_seam_clusters(units, &[], edges);
        let n = units.len();
        let rev_units: Vec<CodeUnitRef> = units.iter().rev().cloned().collect();
        let rev_edges: Vec<ClusterEdge> = edges
            .iter()
            .rev()
            .map(|e| near(n - 1 - e.right, n - 1 - e.left, e.jaccard))
            .collect();
        let reversed = build_seam_clusters(&rev_units, &[], &rev_edges);
        let fwd = serde_json::to_string(&forward).unwrap_or_default();
        let rev = serde_json::to_string(&reversed).unwrap_or_default();
        (forward, fwd, rev)
    }

    #[test]
    fn near_clone_chains_do_not_collapse_but_dense_cliques_do() {
        let units: Vec<CodeUnitRef> = ["a", "b", "c", "d"]
            .iter()
            .map(|r| unit(r, "src/lib.rs", "f", 20))
            .collect();

        // A—B—C—D: each node only touches its neighbours.
        let chain = [near(0, 1, 0.9), near(1, 2, 0.8), near(2, 3, 0.7)];
        let (clusters, fwd, rev) = clusters_both_orders(&units, &chain);
        assert!(!fwd.is_empty());
        assert_eq!(fwd, rev);
        assert!(clusters.iter().all(|c| c.member_count < 4), "{clusters:?}");
        let sizes: Vec<usize> = clusters.iter().map(|c| c.member_count).collect();
        assert_eq!(sizes, vec![3]);

        // An 8-node chain is cut into small pieces instead of one mega-cluster.
        let long: Vec<CodeUnitRef> = (0..8)
            .map(|r| unit(&format!("r{r}"), "src/lib.rs", "f", 20))
            .collect();
        let long_chain: Vec<ClusterEdge> = (0..7).map(|i| near(i, i + 1, 0.8)).collect();
        let (clusters, fwd, rev) = clusters_both_orders(&long, &long_chain);
        assert_eq!(fwd, rev);
        assert!(clusters.len() >= 2, "{clusters:?}");
        assert!(clusters.iter().all(|c| c.member_count <= 3), "{clusters:?}");

        // A dense 4-clique is one community.
        let clique: Vec<ClusterEdge> = (0..4)
            .flat_map(|a| (a + 1..4).map(move |b| near(a, b, 0.8)))
            .collect();
        let (clusters, fwd, rev) = clusters_both_orders(&units, &clique);
        assert_eq!(fwd, rev);
        assert_eq!(clusters.len(), 1);
        assert_eq!(clusters[0].member_count, 4);
        assert_eq!(clusters[0].exact_kind, ExactMatchKind::NearClone);
        assert!((clusters[0].avg_jaccard - 0.8).abs() < 1e-9);
    }

    #[test]
    fn near_clone_pair_always_merges_and_weak_third_member_is_rejected() {
        let units: Vec<CodeUnitRef> = ["a", "b", "c"]
            .iter()
            .map(|r| unit(r, "src/lib.rs", "f", 20))
            .collect();
        // A single weak verified edge still forms a 2-member cluster.
        let clusters = build_seam_clusters(&units, &[], &[near(0, 1, 0.26)]);
        assert_eq!(clusters.len(), 1);
        assert_eq!(clusters[0].member_count, 2);
        // C joins {A, B} only through edges above the community Jaccard floors.
        let weak = build_seam_clusters(
            &units,
            &[],
            &[near(0, 1, 0.9), near(0, 2, 0.26), near(1, 2, 0.26)],
        );
        let sizes: Vec<usize> = weak.iter().map(|c| c.member_count).collect();
        assert_eq!(sizes, vec![2]);
        let strong = build_seam_clusters(
            &units,
            &[],
            &[near(0, 1, 0.9), near(0, 2, 0.6), near(1, 2, 0.5)],
        );
        let sizes: Vec<usize> = strong.iter().map(|c| c.member_count).collect();
        assert_eq!(sizes, vec![3]);
    }

    #[test]
    fn exact_core_stays_together_and_absorbs_near_clone() {
        let mut units: Vec<CodeUnitRef> = (0..4)
            .map(|r| unit(&format!("r{r}"), "src/lib.rs", "f", 20))
            .collect();
        units.push(unit("x", "src/lib.rs", "g", 20));
        let exact = |l, r| ClusterEdge {
            left: l,
            right: r,
            jaccard: 1.0,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
        };
        let edges = [exact(0, 1), exact(0, 2), exact(0, 3), near(3, 4, 0.7)];
        let clusters = build_seam_clusters(&units, &[vec![0, 1, 2, 3]], &edges);
        assert_eq!(clusters.len(), 1);
        assert_eq!(clusters[0].member_count, 5);
        assert_eq!(clusters[0].exact_kind, ExactMatchKind::NearClone);
    }

    fn exact_pair(
        units: &mut Vec<CodeUnitRef>,
        edges: &mut Vec<ClusterEdge>,
        a: CodeUnitRef,
        b: CodeUnitRef,
    ) {
        let left = units.len();
        units.push(a);
        units.push(b);
        edges.push(ClusterEdge {
            left,
            right: left + 1,
            jaccard: 1.0,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
        });
    }

    #[test]
    fn boilerplate_and_synced_mirrors_are_tagged_and_ranked_below_logic() {
        let mut units = Vec::new();
        let mut edges = Vec::new();
        let display = "<MyErr as fmt::Display>::fmt";
        exact_pair(
            &mut units,
            &mut edges,
            unit("a", "src/err.rs", display, 20),
            unit("b", "src/err.rs", display, 20),
        );
        exact_pair(
            &mut units,
            &mut edges,
            unit("a", "src/cfg.rs", "parse_config", 20),
            unit("b", "src/cfg.rs", "parse_config", 20),
        );
        let mirror = "cairn-policy/contracts.ncl";
        exact_pair(
            &mut units,
            &mut edges,
            unit("a", mirror, "Stage", 20),
            unit("b", mirror, "Stage", 20),
        );
        let clusters = build_seam_clusters(&units, &[], &edges);

        let categories: Vec<SeamCategory> = clusters.iter().map(|c| c.category).collect();
        assert_eq!(
            categories,
            vec![
                SeamCategory::Logic,
                SeamCategory::SyncedMirror,
                SeamCategory::TraitBoilerplate
            ]
        );
        let logic = clusters[0].roi_score;
        assert!((clusters[1].roi_score - logic * 0.35).abs() < 1e-9);
        assert!((clusters[2].roi_score - logic * 0.20).abs() < 1e-9);
        // `Logic` keeps the documented formula unchanged.
        assert!(
            (logic - roi_score(ExactMatchKind::ExactNormalizedAst, 1.0, 20, 2, 2)).abs() < 1e-9
        );

        let json = serde_json::to_string(&clusters[2]).unwrap_or_default();
        assert!(
            json.contains("\"category\":\"trait-boilerplate\""),
            "{json}"
        );
    }

    #[test]
    fn seam_classification_edges() {
        let tiny_ncl = |repo: &str| {
            let mut u = unit(repo, "policy/enums.ncl", "is_stage", 2);
            u.token_count = 20;
            u
        };
        assert_eq!(
            classify_seam(&[tiny_ncl("a"), tiny_ncl("b")]),
            SeamCategory::TraitBoilerplate
        );
        // One logic member keeps the whole cluster `Logic`.
        let mixed = [
            unit("a", "src/x.rs", "<E as From<io::Error>>::from", 5),
            unit("b", "src/x.rs", "convert", 5),
        ];
        assert_eq!(classify_seam(&mixed), SeamCategory::Logic);
        // Mirrors are classified whenever every copy across >= 2 repos lives under the same
        // synced mirror root segment (including split/renamed files such as
        // `cairn-policy/{default,upstream-default,shared-policy-fields}.ncl`).
        let vend = |repo: &str, path: &str| unit(repo, path, "f", 20);
        assert_eq!(
            classify_seam(&[
                vend("a", "vendor/x/src/lib.rs"),
                vend("b", "vendor/x/src/lib.rs")
            ]),
            SeamCategory::SyncedMirror
        );
        assert_eq!(
            classify_seam(&[
                vend("a", "cairn-policy/default.ncl"),
                vend("b", "cairn-policy/upstream-default.ncl"),
                vend("mantle", "cairn-policy/shared-policy-fields.ncl"),
            ]),
            SeamCategory::SyncedMirror
        );
        assert_eq!(
            classify_seam(&[
                vend("a", "vendor/x/src/lib.rs"),
                vend("b", "vendor/y/src/lib.rs")
            ]),
            SeamCategory::SyncedMirror
        );
        assert_eq!(
            classify_seam(&[
                vend("a", "policies/cairn-policy/default.ncl"),
                vend("b", "cairn-policy\\shared-policy-fields.ncl"),
            ]),
            SeamCategory::SyncedMirror
        );
        assert_eq!(
            classify_seam(&[
                vend("a", ".cairn/policy/a.ncl"),
                vend("b", ".cairn/policy/b.ncl"),
            ]),
            SeamCategory::SyncedMirror
        );
        assert_eq!(
            classify_seam(&[
                vend("a", "third_party/foo/lib.rs"),
                vend("b", "third_party/bar/lib.rs"),
            ]),
            SeamCategory::SyncedMirror
        );
        // Same repo only stays `Logic`.
        assert_eq!(
            classify_seam(&[
                vend("a", "vendor/x/src/lib.rs"),
                vend("a", "vendor/x/src/lib.rs")
            ]),
            SeamCategory::Logic
        );
        // Different synced mirror roots stay `Logic`.
        assert_eq!(
            classify_seam(&[
                vend("a", "vendor/x/src/lib.rs"),
                vend("b", "third_party/x/src/lib.rs"),
            ]),
            SeamCategory::Logic
        );
        // Mixing a mirrored file with a non-mirrored file stays `Logic`.
        assert_eq!(
            classify_seam(&[
                vend("a", "cairn-policy/default.ncl"),
                vend("b", "src/default.ncl"),
            ]),
            SeamCategory::Logic
        );
        // Unrelated files outside mirror roots (even if named like a root) stay `Logic`.
        assert_eq!(
            classify_seam(&[vend("a", "src/vendor.rs"), vend("b", "src/vendor.rs")]),
            SeamCategory::Logic
        );
        assert_eq!(
            classify_seam(&[
                vend("a", "policy/default.ncl"),
                vend("b", "policy/shared-policy-fields.ncl"),
            ]),
            SeamCategory::Logic
        );
    }

    #[test]
    fn legacy_cluster_json_without_new_fields_deserializes() {
        let mut value = serde_json::to_value(make_cluster(
            &[
                unit("a", "src/x.rs", "f", 10),
                unit("b", "src/x.rs", "f", 10),
            ],
            &[0, 1],
            &[1.0],
            ExactMatchKind::ExactNormalizedAst,
        ))
        .unwrap_or_default();
        if let Some(obj) = value.as_object_mut() {
            obj.remove("category");
        }
        let back: SeamCluster = serde_json::from_value(value).expect("legacy seam cluster");
        assert_eq!(back.category, SeamCategory::Logic);
    }

    #[test]
    fn dependency_reuse_category_boosts_roi_and_yields_to_boilerplate_and_mirror() {
        let fp = unit("zzz-app", "src/lib.rs", "compute", 40);
        let mut dep = unit("dep:cargo:aaa@1.0", "src/lib.rs", "compute", 40);
        dep.role = SourceRole::DirectDependency;

        assert_eq!(
            classify_seam(&[fp.clone(), dep.clone()]),
            SeamCategory::DependencyReuse
        );
        assert!((SeamCategory::DependencyReuse.roi_multiplier() - 1.35).abs() < 1e-9);

        let logic_cluster = make_cluster(
            &[fp.clone(), unit("other-app", "src/lib.rs", "compute", 40)],
            &[0, 1],
            &[1.0],
            ExactMatchKind::ExactNormalizedAst,
        );
        let reuse_cluster = make_cluster(
            &[dep.clone(), fp.clone()],
            &[0, 1],
            &[1.0],
            ExactMatchKind::ExactNormalizedAst,
        );
        assert_eq!(reuse_cluster.category, SeamCategory::DependencyReuse);
        assert!((reuse_cluster.roi_score - logic_cluster.roi_score * 1.35).abs() < 1e-9);
        // Role-first canonical order ensures FirstParty leads members[0].
        assert_eq!(reuse_cluster.members[0].repo, "zzz-app");
        assert_eq!(reuse_cluster.members[1].repo, "dep:cargo:aaa@1.0");

        // TraitBoilerplate takes precedence over DependencyReuse (including serde & async I/O).
        for sym in [
            "<A as fmt::Display>::fmt",
            "<BoundedText as serde::Serialize>::serialize",
            "<Blake3Hex as Deserialize<'de>>::deserialize",
            "<PrefixedIo<T> as AsyncWrite>::poll_write",
            "<Framed as AsyncRead>::poll_read",
        ] {
            let mut fp_trait = unit("app", "src/lib.rs", sym, 10);
            let mut dep_trait = unit("dep:cargo:url@2.5.8", "src/lib.rs", sym, 10);
            dep_trait.role = SourceRole::DirectDependency;
            fp_trait.role = SourceRole::FirstParty;
            assert_eq!(
                classify_seam(&[fp_trait, dep_trait]),
                SeamCategory::TraitBoilerplate,
                "expected TraitBoilerplate for {sym}"
            );
        }

        // SyncedMirror takes precedence over DependencyReuse.
        let fp_mir = unit("app", "vendor/pol/x.rs", "f", 20);
        let mut dep_mir = unit("dep:cargo:x@1.0", "vendor/pol/x.rs", "f", 20);
        dep_mir.role = SourceRole::DirectDependency;
        assert_eq!(
            classify_seam(&[fp_mir, dep_mir]),
            SeamCategory::SyncedMirror
        );
    }

    #[test]
    fn structural_type_clusters_with_scope_drops_dep_only_under_first_party_vs_deps() {
        let mut dep_a = shape("dep:cargo:a@1.0", "JobA", "dep-only", 2, &[]);
        dep_a.role = SourceRole::DirectDependency;
        let mut dep_b = shape("dep:cargo:b@1.0", "JobB", "dep-only", 2, &[]);
        dep_b.role = SourceRole::TransitiveDependency;

        let fp = shape("zzz-app", "MyJob", "mixed", 2, &[]);
        let mut dep_mix = shape("dep:cargo:aaa@1.0", "LibJob", "mixed", 2, &[]);
        dep_mix.role = SourceRole::DirectDependency;

        let shapes = vec![dep_a, dep_b, dep_mix, fp];
        let fp_only = build_structural_type_clusters_with_scope(
            &shapes,
            CrossRepoPolicy::CrossRepoOnly,
            DepMatchScope::FirstPartyVsDeps,
        );
        assert_eq!(fp_only.len(), 1);
        assert_eq!(fp_only[0].shape_blake3, "mixed");
        assert_eq!(fp_only[0].members[0].repo, "zzz-app");
        assert_eq!(fp_only[0].members[0].role, SourceRole::FirstParty);

        let all = build_structural_type_clusters_with_scope(
            &shapes,
            CrossRepoPolicy::CrossRepoOnly,
            DepMatchScope::IncludeDepVsDep,
        );
        assert_eq!(all.len(), 2);
    }

    #[test]
    fn classifies_lean_typeclass_instances_and_short_meta_as_boilerplate() {
        let repr_a = unit("repo-a", "lean/A.lean", "instance_Repr_Foo", 12);
        let repr_b = unit("repo-b", "lean/B.lean", "instance_Repr_Bar", 12);
        assert_eq!(
            classify_seam(&[repr_a, repr_b]),
            SeamCategory::TraitBoilerplate
        );

        let mut meta_a = unit("repo-a", "lean/A.lean", "Widget_meta", 3);
        meta_a.token_count = 30;
        let mut meta_b = unit("repo-b", "lean/B.lean", "Gadget_meta", 3);
        meta_b.token_count = 30;
        assert_eq!(
            classify_seam(&[meta_a, meta_b]),
            SeamCategory::TraitBoilerplate
        );

        let logic_a = unit("repo-a", "lean/A.lean", "verify_step", 25);
        let logic_b = unit("repo-b", "lean/B.lean", "check_step", 25);
        assert_eq!(classify_seam(&[logic_a, logic_b]), SeamCategory::Logic);
    }
}
