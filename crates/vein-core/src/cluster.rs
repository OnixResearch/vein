//! Connected-component seam clusters, earned-abstraction ROI ranking, and
//! structural type clusters.
//!
//! # Earned-abstraction ROI
//!
//! ```text
//! duplicated_lines = (member_count - 1) * avg_lines
//! safety_factor    = 1.5                 for ExactNormalizedAst
//!                    1.25                for LiteralParameterized
//!                    0.85 * avg_jaccard  for NearClone
//! spread_bonus     = 1 + 0.35 * (repo_count - 1) + 0.15 * (crate_count - 1)
//! roi_score        = duplicated_lines * spread_bonus * safety_factor
//! ```
//!
//! `crate_count` counts distinct `(repo, crate_prefix)` pairs, where the crate prefix is
//! the path before its `src/` segment (or the parent directory when there is none).
//! Clusters sort by `roi_score` desc, then `duplicated_lines` desc, then `id` asc.

use std::collections::{BTreeMap, BTreeSet};

use crate::index::{CodeUnitRef, CrossRepoPolicy, ExactMatchKind};
use crate::normalize::{TypeDeclKind, UnitKind};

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

/// A connected component of duplicated code units: one earned-abstraction seam.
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
    pub roi_score: f64,
    pub members: Vec<CodeUnitRef>,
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

fn kind_strength(kind: ExactMatchKind) -> u8 {
    match kind {
        ExactMatchKind::ExactNormalizedAst => 2,
        ExactMatchKind::LiteralParameterized => 1,
        ExactMatchKind::NearClone => 0,
    }
}

fn member_order(a: &CodeUnitRef, b: &CodeUnitRef) -> std::cmp::Ordering {
    a.repo
        .cmp(&b.repo)
        .then_with(|| a.path.cmp(&b.path))
        .then_with(|| a.start_line.cmp(&b.start_line))
        .then_with(|| a.symbol.cmp(&b.symbol))
}

/// Total, content-only order over unit metadata: site first (`repo`, `path`,
/// `start_line`, `symbol`), then every remaining field. Units comparing `Equal` are
/// indistinguishable in any report, so sorting by this key erases input order.
pub(crate) fn canonical_unit_order(a: &CodeUnitRef, b: &CodeUnitRef) -> std::cmp::Ordering {
    member_order(a, b)
        .then_with(|| a.kind.cmp(&b.kind))
        .then_with(|| a.end_line.cmp(&b.end_line))
        .then_with(|| a.line_count.cmp(&b.line_count))
        .then_with(|| a.token_count.cmp(&b.token_count))
        .then_with(|| a.strict_blake3.cmp(&b.strict_blake3))
        .then_with(|| a.literal_blake3.cmp(&b.literal_blake3))
        .then_with(|| a.blake3.cmp(&b.blake3))
        .then_with(|| a.is_test.cmp(&b.is_test))
}

/// Group units into seam clusters.
///
/// `groups` are exact-equivalence buckets whose members are always merged;
/// `edges` are verified pairs. Only components containing at least one edge are emitted.
pub fn build_seam_clusters(
    units: &[CodeUnitRef],
    groups: &[Vec<usize>],
    edges: &[ClusterEdge],
) -> Vec<SeamCluster> {
    let mut dsu = DisjointSet::new(units.len());
    for group in groups {
        if let Some((&first, rest)) = group.split_first() {
            for &m in rest {
                dsu.union(first, m);
            }
        }
    }
    for e in edges {
        dsu.union(e.left, e.right);
    }

    // Root -> (edge jaccards, weakest kind).
    let mut stats: BTreeMap<usize, (Vec<f64>, ExactMatchKind)> = BTreeMap::new();
    for e in edges {
        let root = dsu.find(e.left);
        let entry = stats
            .entry(root)
            .or_insert_with(|| (Vec::new(), ExactMatchKind::ExactNormalizedAst));
        entry.0.push(e.jaccard);
        if kind_strength(e.exact_kind) < kind_strength(entry.1) {
            entry.1 = e.exact_kind;
        }
    }

    // Collect members per root in unit-index order (BTreeMap keeps it deterministic).
    let mut components: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for idx in 0..units.len() {
        let root = dsu.find(idx);
        if stats.contains_key(&root) {
            components.entry(root).or_default().push(idx);
        }
    }

    let mut clusters: Vec<SeamCluster> = components
        .into_iter()
        .filter_map(|(root, idxs)| {
            let (jaccards, exact_kind) = stats.remove(&root)?;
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
    let repo_count = members.iter().map(|m| m.repo.as_str()).collect::<BTreeSet<_>>().len();
    let crate_count = members
        .iter()
        .map(|m| (m.repo.as_str(), crate_prefix(&m.path)))
        .collect::<BTreeSet<_>>()
        .len();
    let total_lines: usize = members.iter().map(|m| m.line_count).sum();
    let avg_lines = total_lines / member_count.max(1);
    let duplicated_lines = member_count.saturating_sub(1) * avg_lines;
    let min_jaccard = jaccards.iter().copied().fold(f64::INFINITY, f64::min);
    let min_jaccard = if min_jaccard.is_finite() { min_jaccard } else { 0.0 };
    let avg_jaccard = jaccards.iter().sum::<f64>() / jaccards.len().max(1) as f64;
    let kind = members.first().map_or(UnitKind::Function, |m| m.kind);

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
        roi_score: roi_score(exact_kind, avg_jaccard, duplicated_lines, repo_count, crate_count),
        members,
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
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct TypeMemberRef {
    pub repo: String,
    pub path: String,
    pub name: String,
    pub line: usize,
    pub serde_attrs: Vec<String>,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct StructuralTypeCluster {
    pub shape_blake3: String,
    pub kind: TypeDeclKind,
    pub canonical_signature: String,
    pub member_count: usize,
    pub repo_count: usize,
    pub members: Vec<TypeMemberRef>,
}

fn type_kind_rank(kind: TypeDeclKind) -> u8 {
    match kind {
        TypeDeclKind::Struct => 0,
        TypeDeclKind::Enum => 1,
        TypeDeclKind::Trait => 2,
    }
}

/// Group types with identical `(kind, shape_blake3)` into clusters of `>= 2` members.
///
/// Trivial shapes (fewer than 2 fields/variants and no serde attributes) are skipped.
/// Under [`CrossRepoPolicy::CrossRepoOnly`] a cluster must span at least two repos.
/// Sorted by `member_count` desc, `repo_count` desc, then `shape_blake3` asc.
pub fn build_structural_type_clusters(
    shapes: &[TypeShape],
    cross_repo: CrossRepoPolicy,
) -> Vec<StructuralTypeCluster> {
    let mut buckets: BTreeMap<(u8, &str), Vec<&TypeShape>> = BTreeMap::new();
    for s in shapes {
        if s.shape_blake3.is_empty() || (s.field_count < 2 && s.serde_attrs.is_empty()) {
            continue;
        }
        buckets
            .entry((type_kind_rank(s.kind), s.shape_blake3.as_str()))
            .or_default()
            .push(s);
    }

    let mut clusters: Vec<StructuralTypeCluster> = buckets
        .into_values()
        .filter_map(|mut group| {
            if group.len() < 2 {
                return None;
            }
            group.sort_by(|a, b| {
                a.repo
                    .cmp(&b.repo)
                    .then_with(|| a.path.cmp(&b.path))
                    .then_with(|| a.line.cmp(&b.line))
                    .then_with(|| a.name.cmp(&b.name))
            });
            let repo_count = group.iter().map(|s| s.repo.as_str()).collect::<BTreeSet<_>>().len();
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
                    })
                    .collect(),
            })
        })
        .collect();
    clusters.sort_by(|a, b| {
        b.member_count
            .cmp(&a.member_count)
            .then_with(|| b.repo_count.cmp(&a.repo_count))
            .then_with(|| a.shape_blake3.cmp(&b.shape_blake3))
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
        let units = vec![unit("a", "src/x.rs", "f", 10), unit("a", "src/y.rs", "g", 10)];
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
}
