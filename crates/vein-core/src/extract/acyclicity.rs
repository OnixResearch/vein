//! Canonical pure acyclicity guards refining `proofs/VeinAcyclicity.lean`.
//!
//! Every function in this module is a 1-to-1 executable Rust refinement of the
//! formally verified definitions and preconditions in `VeinAcyclicity.lean`:
//! - [`can_reach`] refines `VeinAcyclicity.canReach` (Theorems 5a/5b:
//!   `bfs_guard_sound`, `can_reach_iff_reach`).
//! - [`would_create_cycle`] refines `VeinAcyclicity.wouldCreateCycle`
//!   (`would_create_cycle_sound`).
//! - [`import_dag_addition_is_acyclic`] refines the preconditions of Theorem 1
//!   (`VeinAcyclicity.import_dag_preserves_acyclic` and its converse
//!   `import_dag_cycle_if_back_reach`).
//! - [`delegation_is_acyclic`] refines Theorem 2 + Theorem 5
//!   (`VeinAcyclicity.delegation_with_bfs_guard_preserves_acyclic`).

use std::collections::{BTreeMap, BTreeSet};

/// Executable bounded BFS reachability checker refining `VeinAcyclicity.canReach`.
///
/// Returns `true` iff `dst` is reachable from `src` in at least `1` and at most `bound`
/// directed edges along `edges`.
///
/// When every vertex in `edges` is strictly below `bound` (`NodesBounded edges bound`),
/// Theorem `VeinAcyclicity.can_reach_iff_reach` proves that this function returns `true`
/// iff `dst` is transitively reachable from `src` in `EdgeGraph edges` (zero false
/// negatives and zero false positives).
pub fn can_reach(edges: &[(usize, usize)], bound: usize, src: usize, dst: usize) -> bool {
    if bound == 0 {
        return false;
    }

    let mut reached = BTreeSet::new();
    for &(u, v) in edges {
        if u == src {
            if v == dst {
                return true;
            }
            reached.insert(v);
        }
    }

    let mut wave = reached.clone();
    for _ in 0..(bound - 1) {
        if wave.is_empty() {
            break;
        }
        let mut next_wave = BTreeSet::new();
        for &(u, v) in edges {
            if wave.contains(&u) && reached.insert(v) {
                if v == dst {
                    return true;
                }
                next_wave.insert(v);
            }
        }
        wave = next_wave;
    }

    false
}

/// Executable cycle guard refining `VeinAcyclicity.wouldCreateCycle`.
///
/// Returns `true` iff adding directed edge `from_node -> to_node` to `edges` would
/// introduce a cycle (either a self-loop `from_node == to_node` or a back-path from
/// `to_node` to `from_node` within `bound` steps).
pub fn would_create_cycle(
    edges: &[(usize, usize)],
    bound: usize,
    from_node: usize,
    to_node: usize,
) -> bool {
    from_node == to_node || can_reach(edges, bound, to_node, from_node)
}

/// Executable import-DAG acyclicity guard refining `VeinAcyclicity.import_dag_preserves_acyclic`.
///
/// Given an acyclic `bound`-bounded import graph `edges`, returns `true` iff hoisting
/// shared declarations into module `target` (adding edges `c -> target` for every
/// `c` in `consumers` and `target -> d` for every `d` in `target_imports`) preserves
/// acyclicity:
/// - `target` is not in `consumers`,
/// - `target` is not in `target_imports`,
/// - `target` cannot reach any `c` in `consumers`,
/// - no `d` in `target_imports` can reach `target`, and
/// - no `d` in `target_imports` equals or can reach any `c` in `consumers`.
pub fn import_dag_addition_is_acyclic(
    edges: &[(usize, usize)],
    bound: usize,
    target: usize,
    consumers: &[usize],
    target_imports: &[usize],
) -> bool {
    for &c in consumers {
        if c == target || can_reach(edges, bound, target, c) {
            return false;
        }
    }

    for &d in target_imports {
        if d == target || can_reach(edges, bound, d, target) {
            return false;
        }
        for &c in consumers {
            if d == c || can_reach(edges, bound, d, c) {
                return false;
            }
        }
    }

    true
}

/// Executable delegation call-graph guard refining
/// `VeinAcyclicity.delegation_with_bfs_guard_preserves_acyclic`.
///
/// Given an acyclic `bound`-bounded call graph `edges`, returns `true` iff replacing
/// `dup`'s outgoing calls with a delegating call `dup -> canon` preserves acyclicity.
pub fn delegation_is_acyclic(
    edges: &[(usize, usize)],
    bound: usize,
    dup: usize,
    canon: usize,
) -> bool {
    !would_create_cycle(edges, bound, dup, canon)
}

/// Deterministically intern all vertices in `adj` (keys and neighbors) plus `extra_nodes`
/// into `0..n` in sorted `Ord` order, returning `(index, edges, bound)` where every vertex
/// in `edges` is strictly below `bound = index.len()`.
fn intern_adj<'a, K: Ord>(
    adj: &'a BTreeMap<K, BTreeSet<K>>,
    extra_nodes: &[&'a K],
) -> (BTreeMap<&'a K, usize>, Vec<(usize, usize)>, usize) {
    let mut nodes: BTreeSet<&'a K> = BTreeSet::new();
    for (u, neighbors) in adj {
        nodes.insert(u);
        for v in neighbors {
            nodes.insert(v);
        }
    }
    for &k in extra_nodes {
        nodes.insert(k);
    }

    let index: BTreeMap<&'a K, usize> = nodes
        .into_iter()
        .enumerate()
        .map(|(idx, k)| (k, idx))
        .collect();

    let mut edges = Vec::new();
    for (u, neighbors) in adj {
        if let Some(&u_id) = index.get(u) {
            for v in neighbors {
                if let Some(&v_id) = index.get(v) {
                    edges.push((u_id, v_id));
                }
            }
        }
    }

    let bound = index.len();
    (index, edges, bound)
}

/// Keyed-graph adapter for [`can_reach`].
///
/// Deterministically interns all vertices of `adj` (plus `src` and `dst`) into `0..n` and
/// delegates directly to the verified integer kernel [`can_reach`]. Returns `true` iff
/// `dst` is reachable from `src` in `>= 1` directed edges of `adj`.
pub fn adj_can_reach<K: Ord>(adj: &BTreeMap<K, BTreeSet<K>>, src: &K, dst: &K) -> bool {
    let (index, edges, bound) = intern_adj(adj, &[src, dst]);
    let (Some(&src_id), Some(&dst_id)) = (index.get(src), index.get(dst)) else {
        return false;
    };
    can_reach(&edges, bound, src_id, dst_id)
}

/// Keyed-graph adapter for [`would_create_cycle`].
///
/// Deterministically interns all vertices of `adj` (plus `from` and `to`) into `0..n` and
/// delegates directly to the verified integer kernel [`would_create_cycle`]. Returns `true`
/// iff adding directed edge `from -> to` would introduce a cycle.
pub fn adj_would_create_cycle<K: Ord>(adj: &BTreeMap<K, BTreeSet<K>>, from: &K, to: &K) -> bool {
    let (index, edges, bound) = intern_adj(adj, &[from, to]);
    let (Some(&from_id), Some(&to_id)) = (index.get(from), index.get(to)) else {
        return from == to;
    };
    would_create_cycle(&edges, bound, from_id, to_id)
}

/// Keyed-graph adapter for [`delegation_is_acyclic`].
///
/// Deterministically interns all vertices of `adj` (plus `dup` and `canon`) into `0..n` and
/// delegates directly to the verified integer kernel [`delegation_is_acyclic`]. Returns
/// `true` iff delegating `dup -> canon` preserves acyclicity.
pub fn adj_delegation_is_acyclic<K: Ord>(
    adj: &BTreeMap<K, BTreeSet<K>>,
    dup: &K,
    canon: &K,
) -> bool {
    let (index, edges, bound) = intern_adj(adj, &[dup, canon]);
    let (Some(&dup_id), Some(&canon_id)) = (index.get(dup), index.get(canon)) else {
        return dup != canon;
    };
    delegation_is_acyclic(&edges, bound, dup_id, canon_id)
}

/// Keyed-graph adapter for [`import_dag_addition_is_acyclic`].
///
/// Deterministically interns all vertices of `adj` (plus `target`, `consumers`, and
/// `target_imports`) into `0..n` and delegates directly to the verified integer kernel
/// [`import_dag_addition_is_acyclic`].
pub fn adj_import_dag_addition_is_acyclic<K: Ord>(
    adj: &BTreeMap<K, BTreeSet<K>>,
    target: &K,
    consumers: &BTreeSet<K>,
    target_imports: &BTreeSet<K>,
) -> bool {
    let mut extra: Vec<&K> = Vec::with_capacity(1 + consumers.len() + target_imports.len());
    extra.push(target);
    extra.extend(consumers.iter());
    extra.extend(target_imports.iter());
    let (index, edges, bound) = intern_adj(adj, &extra);
    let Some(&target_id) = index.get(target) else {
        return false;
    };
    let consumer_ids: Vec<usize> = consumers
        .iter()
        .filter_map(|c| index.get(c).copied())
        .collect();
    let import_ids: Vec<usize> = target_imports
        .iter()
        .filter_map(|d| index.get(d).copied())
        .collect();
    import_dag_addition_is_acyclic(&edges, bound, target_id, &consumer_ids, &import_ids)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn can_reach_respects_bound_zero_and_exact_hop_limits() {
        let chain = [(0, 1), (1, 2), (2, 3)];
        assert!(!can_reach(&chain, 0, 0, 1));
        assert!(can_reach(&chain, 1, 0, 1));
        assert!(!can_reach(&chain, 1, 0, 2));
        assert!(can_reach(&chain, 2, 0, 2));
        assert!(!can_reach(&chain, 2, 0, 3));
        assert!(can_reach(&chain, 3, 0, 3));
        assert!(can_reach(&chain, 4, 0, 3));
        assert!(!can_reach(&chain, 4, 3, 0));
    }

    #[test]
    fn can_reach_is_non_empty_reachability() {
        // Without a cycle back to 0, 0 does not reach 0 in >= 1 edge.
        let dag = [(0, 1), (1, 2)];
        assert!(!can_reach(&dag, 3, 0, 0));

        // With a self-loop, 0 reaches 0 in 1 edge.
        let self_loop = [(0, 0)];
        assert!(can_reach(&self_loop, 1, 0, 0));
        assert!(!can_reach(&self_loop, 0, 0, 0));

        // With a 3-cycle, 0 reaches 0 in 3 edges.
        let cycle = [(0, 1), (1, 2), (2, 0)];
        assert!(!can_reach(&cycle, 2, 0, 0));
        assert!(can_reach(&cycle, 3, 0, 0));
    }

    #[test]
    fn would_create_cycle_and_delegation_guard_cover_all_cases() {
        // Diamond DAG: 0 -> 1, 0 -> 2, 1 -> 3, 2 -> 3
        let edges = [(0, 1), (0, 2), (1, 3), (2, 3)];
        // Self-loop always creates a cycle, even when bound == 0.
        assert!(would_create_cycle(&edges, 0, 2, 2));
        assert!(!delegation_is_acyclic(&edges, 0, 2, 2));

        // Adding 3 -> 0 creates a cycle since 0 reaches 3.
        assert!(would_create_cycle(&edges, 4, 3, 0));
        assert!(!delegation_is_acyclic(&edges, 4, 3, 0));

        // Adding 0 -> 3 is acyclic since 3 cannot reach 0.
        assert!(!would_create_cycle(&edges, 4, 0, 3));
        assert!(delegation_is_acyclic(&edges, 4, 0, 3));

        // Adding 1 -> 2 is acyclic since 2 cannot reach 1.
        assert!(!would_create_cycle(&edges, 4, 1, 2));
        assert!(delegation_is_acyclic(&edges, 4, 1, 2));
    }

    #[test]
    fn import_dag_addition_guard_enforces_all_five_preconditions() {
        // Base acyclic DAG:
        //   0 (app_a) -> 2 (core)
        //   1 (app_b) -> 2 (core)
        //   2 (core)  -> 3 (leaf)
        //   4 (shared) is fresh
        let edges = [(0, 2), (1, 2), (2, 3)];
        let bound = 5;

        // Safe: consumers {0, 1} import fresh shared target 4, which imports {2, 3}.
        assert!(import_dag_addition_is_acyclic(
            &edges,
            bound,
            4,
            &[0, 1],
            &[2, 3]
        ));

        // Precondition 1: target in consumers -> self-loop (4 -> 4).
        assert!(!import_dag_addition_is_acyclic(
            &edges,
            bound,
            4,
            &[0, 4],
            &[3]
        ));

        // Precondition 2: target in target_imports -> self-loop (4 -> 4).
        assert!(!import_dag_addition_is_acyclic(
            &edges,
            bound,
            4,
            &[0],
            &[4]
        ));

        // Precondition 3: target reaches a consumer (target = 0 reaches consumer 3 via 0 -> 2 -> 3).
        assert!(!import_dag_addition_is_acyclic(&edges, bound, 0, &[3], &[]));

        // Precondition 4: a target import reaches target (target = 3, import = 0 reaches 3).
        assert!(!import_dag_addition_is_acyclic(
            &edges,
            bound,
            3,
            &[4],
            &[0]
        ));

        // Precondition 5a: target_import equals a consumer (d == c == 2).
        assert!(!import_dag_addition_is_acyclic(
            &edges,
            bound,
            4,
            &[0, 2],
            &[2]
        ));

        // Precondition 5b: target_import reaches a consumer (d = 0 reaches c = 3).
        assert!(!import_dag_addition_is_acyclic(
            &edges,
            bound,
            4,
            &[3],
            &[0]
        ));
    }

    #[test]
    fn handles_empty_graph_disconnected_components_and_duplicate_edges() {
        assert!(!can_reach(&[], 10, 0, 1));
        assert!(would_create_cycle(&[], 10, 5, 5));
        assert!(!would_create_cycle(&[], 10, 5, 6));
        assert!(import_dag_addition_is_acyclic(&[], 10, 0, &[1, 2], &[3, 4]));

        let edges = [(0, 1), (0, 1), (1, 2), (3, 4), (4, 5)];
        assert!(can_reach(&edges, 6, 0, 2));
        assert!(!can_reach(&edges, 6, 0, 5));
        assert!(can_reach(&edges, 6, 3, 5));
        assert!(!would_create_cycle(&edges, 6, 2, 3));
        assert!(delegation_is_acyclic(&edges, 6, 2, 3));
    }

    fn build_adj<K: Ord + Clone>(edges: &[(K, K)]) -> BTreeMap<K, BTreeSet<K>> {
        let mut adj: BTreeMap<K, BTreeSet<K>> = BTreeMap::new();
        for (u, v) in edges {
            adj.entry(u.clone()).or_default().insert(v.clone());
        }
        adj
    }

    #[test]
    fn adj_adapters_agree_with_integer_kernel_on_chains_diamonds_and_cycles() {
        // Transitive chain: 0 -> 1 -> 2 -> 3
        let chain_edges = [(0usize, 1), (1, 2), (2, 3)];
        let chain_adj = build_adj(&chain_edges);
        for u in 0..5 {
            for v in 0..5 {
                assert_eq!(
                    adj_can_reach(&chain_adj, &u, &v),
                    can_reach(&chain_edges, 5, u, v),
                    "can_reach mismatch on chain ({u}, {v})"
                );
                assert_eq!(
                    adj_would_create_cycle(&chain_adj, &u, &v),
                    would_create_cycle(&chain_edges, 5, u, v),
                    "would_create_cycle mismatch on chain ({u}, {v})"
                );
                assert_eq!(
                    adj_delegation_is_acyclic(&chain_adj, &u, &v),
                    delegation_is_acyclic(&chain_edges, 5, u, v),
                    "delegation_is_acyclic mismatch on chain ({u}, {v})"
                );
            }
        }

        // Diamond DAG: a -> b, a -> c, b -> d, c -> d (note `d` is only in neighbor sets)
        let diamond_edges = [(0usize, 1), (0, 2), (1, 3), (2, 3)];
        let diamond_names = ["a", "b", "c", "d", "ghost"];
        let diamond_adj = build_adj(&[("a", "b"), ("a", "c"), ("b", "d"), ("c", "d")]);
        for (i, &u) in diamond_names.iter().enumerate() {
            for (j, &v) in diamond_names.iter().enumerate() {
                assert_eq!(
                    adj_can_reach(&diamond_adj, &u, &v),
                    can_reach(&diamond_edges, 5, i, j),
                    "can_reach mismatch on diamond ({u}, {v})"
                );
                assert_eq!(
                    adj_would_create_cycle(&diamond_adj, &u, &v),
                    would_create_cycle(&diamond_edges, 5, i, j),
                    "would_create_cycle mismatch on diamond ({u}, {v})"
                );
                assert_eq!(
                    adj_delegation_is_acyclic(&diamond_adj, &u, &v),
                    delegation_is_acyclic(&diamond_edges, 5, i, j),
                    "delegation_is_acyclic mismatch on diamond ({u}, {v})"
                );
            }
        }

        // 3-cycle: x -> y -> z -> x
        let cycle_edges = [(0usize, 1), (1, 2), (2, 0)];
        let cycle_adj = build_adj(&[("x", "y"), ("y", "z"), ("z", "x")]);
        let cycle_names = ["x", "y", "z", "outside"];
        for (i, &u) in cycle_names.iter().enumerate() {
            for (j, &v) in cycle_names.iter().enumerate() {
                assert_eq!(
                    adj_can_reach(&cycle_adj, &u, &v),
                    can_reach(&cycle_edges, 4, i, j),
                    "can_reach mismatch on cycle ({u}, {v})"
                );
                assert_eq!(
                    adj_would_create_cycle(&cycle_adj, &u, &v),
                    would_create_cycle(&cycle_edges, 4, i, j),
                    "would_create_cycle mismatch on cycle ({u}, {v})"
                );
                assert_eq!(
                    adj_delegation_is_acyclic(&cycle_adj, &u, &v),
                    delegation_is_acyclic(&cycle_edges, 4, i, j),
                    "delegation_is_acyclic mismatch on cycle ({u}, {v})"
                );
            }
        }
    }

    #[test]
    fn adj_adapters_handle_empty_graphs_unknown_nodes_and_self_loops() {
        let empty: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let a = "a".to_owned();
        let b = "b".to_owned();

        assert!(!adj_can_reach(&empty, &a, &a));
        assert!(!adj_can_reach(&empty, &a, &b));
        assert!(adj_would_create_cycle(&empty, &a, &a));
        assert!(!adj_would_create_cycle(&empty, &a, &b));
        assert!(!adj_delegation_is_acyclic(&empty, &a, &a));
        assert!(adj_delegation_is_acyclic(&empty, &a, &b));

        // Explicit self-loop: a -> a
        let self_loop = build_adj(&[("a", "a")]);
        assert!(adj_can_reach(&self_loop, &"a", &"a"));
        assert!(!adj_can_reach(&self_loop, &"a", &"unknown"));
        assert!(!adj_can_reach(&self_loop, &"unknown", &"a"));
        assert!(!adj_can_reach(&self_loop, &"unknown", &"unknown"));
        assert!(adj_would_create_cycle(&self_loop, &"unknown", &"unknown"));
        assert!(!adj_would_create_cycle(&self_loop, &"unknown", &"a"));
        assert!(!adj_delegation_is_acyclic(
            &self_loop, &"unknown", &"unknown"
        ));
        assert!(adj_delegation_is_acyclic(&self_loop, &"unknown", &"a"));

        // Empty graph import-DAG check with unknown nodes:
        let empty_str: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        assert!(adj_import_dag_addition_is_acyclic(
            &empty_str,
            &"shared",
            &BTreeSet::from(["c1", "c2"]),
            &BTreeSet::from(["d1", "d2"]),
        ));
        // Unknown consumer overlapping unknown target_import must fail closed.
        assert!(!adj_import_dag_addition_is_acyclic(
            &empty_str,
            &"shared",
            &BTreeSet::from(["c1", "overlap"]),
            &BTreeSet::from(["overlap"]),
        ));
        // Unknown target overlapping unknown consumer or target_import must fail closed.
        assert!(!adj_import_dag_addition_is_acyclic(
            &empty_str,
            &"shared",
            &BTreeSet::from(["shared"]),
            &BTreeSet::new(),
        ));
        assert!(!adj_import_dag_addition_is_acyclic(
            &empty_str,
            &"shared",
            &BTreeSet::from(["c1"]),
            &BTreeSet::from(["shared"]),
        ));
    }

    #[test]
    fn adj_import_dag_addition_agrees_with_integer_kernel_on_all_preconditions() {
        // Base acyclic DAG:
        //   0 (app_a) -> 2 (core)
        //   1 (app_b) -> 2 (core)
        //   2 (core)  -> 3 (leaf)
        //   4 (shared) is fresh (not in `adj`)
        let edges = [(0usize, 2), (1, 2), (2, 3)];
        let bound = 5;
        let names = ["app_a", "app_b", "core", "leaf", "shared"];
        let adj = build_adj(&[("app_a", "core"), ("app_b", "core"), ("core", "leaf")]);

        let cases: &[(usize, &[usize], &[usize], bool)] = &[
            // Safe hoisting into fresh target
            (4, &[0, 1], &[2, 3], true),
            // Precondition 1: target in consumers
            (4, &[0, 4], &[3], false),
            // Precondition 2: target in target_imports
            (4, &[0], &[4], false),
            // Precondition 3: target reaches a consumer (app_a -> core -> leaf)
            (0, &[3], &[], false),
            // Precondition 4: target_import reaches target (app_a -> core -> leaf)
            (3, &[4], &[0], false),
            // Precondition 5a: target_import == consumer (core)
            (4, &[0, 2], &[2], false),
            // Precondition 5b: target_import reaches consumer (app_a -> core -> leaf)
            (4, &[3], &[0], false),
        ];

        for &(target, consumers, imports, expected) in cases {
            let int_res = import_dag_addition_is_acyclic(&edges, bound, target, consumers, imports);
            let consumer_set: BTreeSet<&str> = consumers.iter().map(|&i| names[i]).collect();
            let import_set: BTreeSet<&str> = imports.iter().map(|&i| names[i]).collect();
            let adj_res = adj_import_dag_addition_is_acyclic(
                &adj,
                &names[target],
                &consumer_set,
                &import_set,
            );
            assert_eq!(int_res, expected);
            assert_eq!(adj_res, int_res);
        }
    }
}
