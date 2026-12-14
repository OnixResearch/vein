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

use std::collections::BTreeSet;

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
}
