//! Verus + Vermilion Lean 4 kernel-verified proofs for Vein's acyclicity & Lyapunov kernel.
//!
//! Mirrors `crates/vein-core/src/extract/acyclicity.rs` and `proofs/VeinAcyclicity.lean`:
//! - Executable bounded graph reachability (`can_reach_exec` refining `reaches_in_steps`)
//!   with zero OOB panics, zero integer overflow, proven termination, and exact
//!   specification equivalence (`res == reaches_in_steps(...)`, `bound == 0 ==> !res`).
//! - Executable cycle guard (`would_create_cycle_exec`) and delegation acyclicity guard
//!   (`delegation_is_acyclic_exec`) proving self-loop rejection and exact negation of
//!   `would_create_cycle_spec`.
//! - Executable import-DAG acyclicity guard (`import_dag_addition_is_acyclic_exec`)
//!   proving all 5 preconditions of `VeinAcyclicity.import_dag_preserves_acyclic`:
//!   `target ∉ consumers`, `target ∉ target_imports`, no `target ->* c`, no `d ->* target`,
//!   and no `d == c` or `d ->* c`.
//! - Executable per-unit Lyapunov potential (`unit_potential` refining `unit_potential_spec`)
//!   and termination lemma (`lemma_extraction_decreases_potential`) proving strict potential
//!   decrease whenever a non-terminal unit with `body_tokens > delegate_cost` becomes a
//!   terminal delegating wrapper.
//!
//! Every `exec fn` and `proof fn` obligation is discharged directly by the Lean 4 kernel
//! via Vermilion (`vrml run verification acyclicity_proofs.rs`) with zero `sorry`,
//! zero `assume`/`admit`, and zero Z3.

use vstd::prelude::*;

verus! {

// ============================================================================
// Section 1: Step-Indexed Graph Reachability & Executable Frontier Kernel
// ============================================================================

/// Mathematical zero-initialized reachability bitset of length `n` (`0u8` = unreached).
#[verifier::opaque]
pub open spec fn zero_vec_spec(n: int) -> Seq<u8>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        zero_vec_spec(n - 1).push(0u8)
    }
}

/// Single-edge transition for step 1 (`src -> v`): marks `v` reached if `u == src` and `v < len`.
pub open spec fn first_step_one_spec(
    frontier: Seq<u8>,
    src: usize,
    u: usize,
    v: usize,
) -> Seq<u8> {
    if u == src && (v as int) < frontier.len() {
        frontier.update(v as int, 1u8)
    } else {
        frontier
    }
}

/// First-hop frontier scanning `edges[0..edge_limit]` from `src`.
#[verifier::opaque]
pub open spec fn first_step_prefix(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    init: Seq<u8>,
    src: usize,
    edge_limit: int,
) -> Seq<u8>
    decreases edge_limit,
{
    if edge_limit <= 0 {
        init
    } else {
        first_step_one_spec(
            first_step_prefix(src_nodes, dst_nodes, init, src, edge_limit - 1),
            src,
            src_nodes[edge_limit - 1],
            dst_nodes[edge_limit - 1],
        )
    }
}

/// Single-edge relaxation along `(u, v)`: if `u` is currently reached, marks `v` reached.
pub open spec fn relax_one_spec(frontier: Seq<u8>, u: usize, v: usize) -> Seq<u8> {
    if (u as int) < frontier.len() && frontier[u as int] != 0u8 && (v as int) < frontier.len() {
        frontier.update(v as int, 1u8)
    } else {
        frontier
    }
}

/// One full edge-list relaxation sweep over `edges[0..edge_limit]`.
#[verifier::opaque]
pub open spec fn relax_edges_prefix(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    init_frontier: Seq<u8>,
    edge_limit: int,
) -> Seq<u8>
    decreases edge_limit,
{
    if edge_limit <= 0 {
        init_frontier
    } else {
        relax_one_spec(
            relax_edges_prefix(src_nodes, dst_nodes, init_frontier, edge_limit - 1),
            src_nodes[edge_limit - 1],
            dst_nodes[edge_limit - 1],
        )
    }
}

/// One complete frontier expansion across all edges in `(src_nodes, dst_nodes)`.
pub open spec fn expand_frontier_spec(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    frontier: Seq<u8>,
) -> Seq<u8> {
    relax_edges_prefix(src_nodes, dst_nodes, frontier, src_nodes.len() as int)
}

/// Iterated frontier expansion for `steps` sweeps, mirroring `VeinAcyclicity.bfsFrontier`.
#[verifier::opaque]
pub open spec fn bfs_frontier_spec(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    steps: int,
    initial: Seq<u8>,
) -> Seq<u8>
    decreases steps,
{
    if steps <= 0 {
        initial
    } else {
        expand_frontier_spec(
            src_nodes,
            dst_nodes,
            bfs_frontier_spec(src_nodes, dst_nodes, steps - 1, initial),
        )
    }
}

/// Bounded step-indexed reachability specification mirroring `VeinAcyclicity.canReach`
/// and `acyclicity.rs::can_reach`: returns `true` iff `dst < k` is reached from `src`
/// within `1..=k` directed hops over `(src_nodes, dst_nodes)`.
pub open spec fn reaches_in_steps(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    k: int,
    src: usize,
    dst: usize,
) -> bool {
    if k <= 0 || (dst as int) >= k {
        false
    } else {
        let init = zero_vec_spec(k);
        let step1 = first_step_prefix(src_nodes, dst_nodes, init, src, src_nodes.len() as int);
        let final_frontier = bfs_frontier_spec(src_nodes, dst_nodes, k - 1, step1);
        final_frontier[dst as int] != 0u8
    }
}

/// Mathematical cycle-creation guard mirroring `VeinAcyclicity.wouldCreateCycle`.
pub open spec fn would_create_cycle_spec(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    from_node: usize,
    to_node: usize,
) -> bool {
    from_node == to_node || reaches_in_steps(src_nodes, dst_nodes, bound, to_node, from_node)
}

/// Executable helper allocating a zero-initialized reachability bitset of length `n`.
pub fn make_zero_vec(n: usize) -> (v: Vec<u8>)
    ensures
        v@ == zero_vec_spec(n as int),
        v@.len() == n as int,
{
    let mut v: Vec<u8> = Vec::new();
    proof {
        reveal_with_fuel(zero_vec_spec, 1);
    }
    for i in 0..n
        invariant
            v@ == zero_vec_spec(i as int),
            v@.len() == i as int,
    {
        v.push(0u8);
        proof {
            reveal_with_fuel(zero_vec_spec, 1);
        }
    }
    v
}

/// Executable single-edge step-1 update.
pub fn first_step_one_exec(frontier: &mut Vec<u8>, src: usize, u: usize, v: usize)
    ensures
        final(frontier)@ == first_step_one_spec(old(frontier)@, src, u, v),
        final(frontier)@.len() == old(frontier)@.len(),
{
    if u != src {
        return;
    }
    if v >= frontier.len() {
        return;
    }
    frontier.set(v, 1u8);
}

/// Executable first-hop frontier scan over all edges `(src_nodes[i], dst_nodes[i])`.
pub fn first_step_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    frontier: &mut Vec<u8>,
    src: usize,
)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        final(frontier)@ == first_step_prefix(
            src_nodes@,
            dst_nodes@,
            old(frontier)@,
            src,
            src_nodes@.len() as int,
        ),
        final(frontier)@.len() == old(frontier)@.len(),
{
    let n = src_nodes.len();
    proof {
        reveal_with_fuel(first_step_prefix, 1);
    }
    for i in 0..n
        invariant
            n == src_nodes@.len(),
            src_nodes@.len() == dst_nodes@.len(),
            frontier@.len() == old(frontier)@.len(),
            frontier@ == first_step_prefix(
                src_nodes@,
                dst_nodes@,
                old(frontier)@,
                src,
                i as int,
            ),
    {
        let u = src_nodes[i];
        let v = dst_nodes[i];
        first_step_one_exec(frontier, src, u, v);
        proof {
            reveal_with_fuel(first_step_prefix, 1);
        }
    }
}

/// Executable single-edge relaxation update.
pub fn relax_one_exec(frontier: &mut Vec<u8>, u: usize, v: usize)
    ensures
        final(frontier)@ == relax_one_spec(old(frontier)@, u, v),
        final(frontier)@.len() == old(frontier)@.len(),
{
    let len = frontier.len();
    if u >= len {
        return;
    }
    if frontier[u] == 0u8 {
        return;
    }
    if v >= len {
        return;
    }
    frontier.set(v, 1u8);
}

/// Executable frontier expansion sweep over all edges in `(src_nodes, dst_nodes)`.
pub fn expand_frontier_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    frontier: &mut Vec<u8>,
)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        final(frontier)@ == expand_frontier_spec(src_nodes@, dst_nodes@, old(frontier)@),
        final(frontier)@.len() == old(frontier)@.len(),
{
    let n = src_nodes.len();
    proof {
        reveal_with_fuel(relax_edges_prefix, 1);
    }
    for i in 0..n
        invariant
            n == src_nodes@.len(),
            src_nodes@.len() == dst_nodes@.len(),
            frontier@.len() == old(frontier)@.len(),
            frontier@ == relax_edges_prefix(src_nodes@, dst_nodes@, old(frontier)@, i as int),
    {
        let u = src_nodes[i];
        let v = dst_nodes[i];
        relax_one_exec(frontier, u, v);
        proof {
            reveal_with_fuel(relax_edges_prefix, 1);
        }
    }
}

/// Executable bounded reachability checker refining `acyclicity.rs::can_reach`
/// and `VeinAcyclicity.canReach`.
///
/// Proves:
/// - zero index-out-of-bounds panics and zero integer overflow across all iterations,
/// - loop termination,
/// - `bound == 0 ==> !res`,
/// - exact specification refinement: `res == reaches_in_steps(...)`.
pub fn can_reach_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    src: usize,
    dst: usize,
) -> (res: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        bound == 0 ==> !res,
        res == reaches_in_steps(src_nodes@, dst_nodes@, bound as int, src, dst),
{
    if bound == 0 || dst >= bound {
        return false;
    }
    let mut frontier = make_zero_vec(bound);
    first_step_exec(src_nodes, dst_nodes, &mut frontier, src);
    let ghost step1 = frontier@;
    let steps = bound - 1;
    proof {
        reveal_with_fuel(bfs_frontier_spec, 1);
    }
    for k in 0..steps
        invariant
            steps == bound - 1,
            src_nodes@.len() == dst_nodes@.len(),
            frontier@.len() == bound as int,
            frontier@ == bfs_frontier_spec(src_nodes@, dst_nodes@, k as int, step1),
    {
        expand_frontier_exec(src_nodes, dst_nodes, &mut frontier);
        proof {
            reveal_with_fuel(bfs_frontier_spec, 1);
        }
    }
    frontier[dst] != 0u8
}

// ============================================================================
// Section 2: Cycle Guard & Delegation Acyclicity Kernel
// ============================================================================

/// Executable cycle guard refining `acyclicity.rs::would_create_cycle`
/// and `VeinAcyclicity.wouldCreateCycle`.
pub fn would_create_cycle_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    from_node: usize,
    to_node: usize,
) -> (res: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        from_node == to_node ==> res == true,
        res == would_create_cycle_spec(
            src_nodes@,
            dst_nodes@,
            bound as int,
            from_node,
            to_node,
        ),
{
    if from_node == to_node {
        return true;
    }
    can_reach_exec(src_nodes, dst_nodes, bound, to_node, from_node)
}

/// Executable delegation acyclicity guard refining `acyclicity.rs::delegation_is_acyclic`
/// and `VeinAcyclicity.delegation_with_bfs_guard_preserves_acyclic`.
pub fn delegation_is_acyclic_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    dup: usize,
    canon: usize,
) -> (res: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        res == !would_create_cycle_spec(src_nodes@, dst_nodes@, bound as int, dup, canon),
        res ==> dup != canon && !reaches_in_steps(src_nodes@, dst_nodes@, bound as int, canon, dup),
        dup == canon ==> !res,
{
    !would_create_cycle_exec(src_nodes, dst_nodes, bound, dup, canon)
}

// ============================================================================
// Section 3: Import-DAG Acyclicity Guard (All 5 Preconditions of Theorem 1)
// ============================================================================

/// Single-consumer check (Preconditions 1 & 3): `c != target && !reaches(target, c)`.
pub open spec fn consumer_item_safe_spec(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    target: usize,
    c: usize,
) -> bool {
    c != target && !reaches_in_steps(src_nodes, dst_nodes, bound, target, c)
}

/// Preconditions 1 & 3 over `consumers[0..len]`:
/// `target != c` and `!reaches_in_steps(..., target, c)`.
#[verifier::opaque]
pub open spec fn consumers_safe_prefix(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    target: usize,
    consumers: Seq<usize>,
    len: int,
) -> bool
    decreases len,
{
    if len <= 0 {
        true
    } else {
        consumers_safe_prefix(src_nodes, dst_nodes, bound, target, consumers, len - 1)
            && consumer_item_safe_spec(src_nodes, dst_nodes, bound, target, consumers[len - 1])
    }
}

/// Single `(d, c)` pair check (Precondition 5): `d != c && !reaches(d, c)`.
pub open spec fn import_consumer_pair_safe_spec(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    d: usize,
    c: usize,
) -> bool {
    d != c && !reaches_in_steps(src_nodes, dst_nodes, bound, d, c)
}

/// Precondition 5 for one target import `d` against `consumers[0..len]`:
/// `d != c` and `!reaches_in_steps(..., d, c)`.
#[verifier::opaque]
pub open spec fn import_vs_consumers_safe_prefix(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    d: usize,
    consumers: Seq<usize>,
    len: int,
) -> bool
    decreases len,
{
    if len <= 0 {
        true
    } else {
        import_vs_consumers_safe_prefix(src_nodes, dst_nodes, bound, d, consumers, len - 1)
            && import_consumer_pair_safe_spec(src_nodes, dst_nodes, bound, d, consumers[len - 1])
    }
}

/// Single target-import check (Preconditions 2, 4 & 5) for `d`.
pub open spec fn import_item_safe_spec(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    target: usize,
    consumers: Seq<usize>,
    d: usize,
) -> bool {
    d != target
        && !reaches_in_steps(src_nodes, dst_nodes, bound, d, target)
        && import_vs_consumers_safe_prefix(
            src_nodes,
            dst_nodes,
            bound,
            d,
            consumers,
            consumers.len() as int,
        )
}

/// Preconditions 2, 4 & 5 over `target_imports[0..len]`:
/// `d != target`, `!reaches_in_steps(..., d, target)`, and for every `c` in `consumers`,
/// `d != c && !reaches_in_steps(..., d, c)`.
#[verifier::opaque]
pub open spec fn imports_safe_prefix(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    target: usize,
    consumers: Seq<usize>,
    target_imports: Seq<usize>,
    len: int,
) -> bool
    decreases len,
{
    if len <= 0 {
        true
    } else {
        imports_safe_prefix(
            src_nodes,
            dst_nodes,
            bound,
            target,
            consumers,
            target_imports,
            len - 1,
        )
            && import_item_safe_spec(
                src_nodes,
                dst_nodes,
                bound,
                target,
                consumers,
                target_imports[len - 1],
            )
    }
}

/// Complete 5-precondition specification of `VeinAcyclicity.import_dag_preserves_acyclic`.
pub open spec fn import_dag_addition_is_acyclic_spec(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    target: usize,
    consumers: Seq<usize>,
    target_imports: Seq<usize>,
) -> bool {
    consumers_safe_prefix(
        src_nodes,
        dst_nodes,
        bound,
        target,
        consumers,
        consumers.len() as int,
    )
        && imports_safe_prefix(
            src_nodes,
            dst_nodes,
            bound,
            target,
            consumers,
            target_imports,
            target_imports.len() as int,
        )
}

/// Executable single-consumer check (Preconditions 1 & 3).
pub fn consumer_item_safe_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    target: usize,
    c: usize,
) -> (ok: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        ok == consumer_item_safe_spec(src_nodes@, dst_nodes@, bound as int, target, c),
{
    if c == target {
        return false;
    }
    !can_reach_exec(src_nodes, dst_nodes, bound, target, c)
}

/// Executable check for Preconditions 1 & 3 across `consumers`.
pub fn consumers_safe_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    target: usize,
    consumers: &Vec<usize>,
) -> (ok: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        ok == consumers_safe_prefix(
            src_nodes@,
            dst_nodes@,
            bound as int,
            target,
            consumers@,
            consumers@.len() as int,
        ),
{
    let n = consumers.len();
    let mut ok: bool = true;
    proof {
        reveal_with_fuel(consumers_safe_prefix, 1);
    }
    for i in 0..n
        invariant
            n == consumers@.len(),
            src_nodes@.len() == dst_nodes@.len(),
            ok == consumers_safe_prefix(
                src_nodes@,
                dst_nodes@,
                bound as int,
                target,
                consumers@,
                i as int,
            ),
    {
        let c = consumers[i];
        let step_ok = consumer_item_safe_exec(src_nodes, dst_nodes, bound, target, c);
        if !step_ok {
            ok = false;
        }
        proof {
            reveal_with_fuel(consumers_safe_prefix, 1);
        }
    }
    ok
}

/// Executable single `(d, c)` pair check (Precondition 5).
pub fn import_consumer_pair_safe_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    d: usize,
    c: usize,
) -> (ok: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        ok == import_consumer_pair_safe_spec(src_nodes@, dst_nodes@, bound as int, d, c),
{
    if d == c {
        return false;
    }
    !can_reach_exec(src_nodes, dst_nodes, bound, d, c)
}

/// Executable check for Precondition 5 (`d != c && !reaches(d, c)`) across `consumers`.
pub fn import_vs_consumers_safe_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    d: usize,
    consumers: &Vec<usize>,
) -> (ok: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        ok == import_vs_consumers_safe_prefix(
            src_nodes@,
            dst_nodes@,
            bound as int,
            d,
            consumers@,
            consumers@.len() as int,
        ),
{
    let n = consumers.len();
    let mut ok: bool = true;
    proof {
        reveal_with_fuel(import_vs_consumers_safe_prefix, 1);
    }
    for i in 0..n
        invariant
            n == consumers@.len(),
            src_nodes@.len() == dst_nodes@.len(),
            ok == import_vs_consumers_safe_prefix(
                src_nodes@,
                dst_nodes@,
                bound as int,
                d,
                consumers@,
                i as int,
            ),
    {
        let c = consumers[i];
        let step_ok = import_consumer_pair_safe_exec(src_nodes, dst_nodes, bound, d, c);
        if !step_ok {
            ok = false;
        }
        proof {
            reveal_with_fuel(import_vs_consumers_safe_prefix, 1);
        }
    }
    ok
}

/// Executable single target-import check (Preconditions 2, 4 & 5).
pub fn import_item_safe_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    target: usize,
    consumers: &Vec<usize>,
    d: usize,
) -> (ok: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        ok == import_item_safe_spec(
            src_nodes@,
            dst_nodes@,
            bound as int,
            target,
            consumers@,
            d,
        ),
{
    if d == target {
        return false;
    }
    if can_reach_exec(src_nodes, dst_nodes, bound, d, target) {
        return false;
    }
    import_vs_consumers_safe_exec(src_nodes, dst_nodes, bound, d, consumers)
}

/// Executable check for Preconditions 2, 4 & 5 across `target_imports`.
pub fn imports_safe_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    target: usize,
    consumers: &Vec<usize>,
    target_imports: &Vec<usize>,
) -> (ok: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        ok == imports_safe_prefix(
            src_nodes@,
            dst_nodes@,
            bound as int,
            target,
            consumers@,
            target_imports@,
            target_imports@.len() as int,
        ),
{
    let m = target_imports.len();
    let mut ok: bool = true;
    proof {
        reveal_with_fuel(imports_safe_prefix, 1);
    }
    for j in 0..m
        invariant
            m == target_imports@.len(),
            src_nodes@.len() == dst_nodes@.len(),
            ok == imports_safe_prefix(
                src_nodes@,
                dst_nodes@,
                bound as int,
                target,
                consumers@,
                target_imports@,
                j as int,
            ),
    {
        let d = target_imports[j];
        let item_ok = import_item_safe_exec(src_nodes, dst_nodes, bound, target, consumers, d);
        if !item_ok {
            ok = false;
        }
        proof {
            reveal_with_fuel(imports_safe_prefix, 1);
        }
    }
    ok
}

/// Executable import-DAG acyclicity guard mirroring `acyclicity.rs::import_dag_addition_is_acyclic`
/// and proving all 5 preconditions of `VeinAcyclicity.import_dag_preserves_acyclic`.
pub fn import_dag_addition_is_acyclic_exec(
    src_nodes: &Vec<usize>,
    dst_nodes: &Vec<usize>,
    bound: usize,
    target: usize,
    consumers: &Vec<usize>,
    target_imports: &Vec<usize>,
) -> (res: bool)
    requires
        src_nodes@.len() == dst_nodes@.len(),
    ensures
        res == import_dag_addition_is_acyclic_spec(
            src_nodes@,
            dst_nodes@,
            bound as int,
            target,
            consumers@,
            target_imports@,
        ),
{
    let c_ok = consumers_safe_exec(src_nodes, dst_nodes, bound, target, consumers);
    let i_ok = imports_safe_exec(
        src_nodes,
        dst_nodes,
        bound,
        target,
        consumers,
        target_imports,
    );
    c_ok && i_ok
}

// ============================================================================
// Section 4: Lyapunov Potential & Termination Kernel (Theorem 3)
// ============================================================================

/// Mathematical per-unit Lyapunov potential mirroring `VeinAcyclicity.unitPotential`:
/// terminal wrappers have potential `0`; non-terminal units have strictly positive
/// potential `1 + max(0, body_tokens - delegate_cost) >= 1`.
pub open spec fn unit_potential_spec(
    is_terminal: bool,
    body_tokens: int,
    delegate_cost: int,
) -> int {
    if is_terminal {
        0
    } else if body_tokens > delegate_cost {
        1 + (body_tokens - delegate_cost)
    } else {
        1
    }
}

/// Executable per-unit Lyapunov potential proving zero overflow and exact refinement
/// of `unit_potential_spec`.
pub fn unit_potential(
    is_terminal: bool,
    body_tokens: u64,
    delegate_cost: u64,
) -> (p: u64)
    requires
        body_tokens < u64::MAX,
    ensures
        p as int == unit_potential_spec(is_terminal, body_tokens as int, delegate_cost as int),
        is_terminal ==> p == 0u64,
        !is_terminal ==> p >= 1u64,
        (!is_terminal && body_tokens > delegate_cost) ==>
            (p as int) == 1 + (body_tokens as int) - (delegate_cost as int),
{
    if is_terminal {
        0u64
    } else if body_tokens > delegate_cost {
        1u64 + (body_tokens - delegate_cost)
    } else {
        1u64
    }
}

/// Proof lemma (Theorem 3a): converting a non-terminal unit with `body_tokens > delegate_cost`
/// into a terminal delegating wrapper strictly decreases both its per-unit potential
/// (`new_pot < old_pot`, with `new_pot == 0`) and total repository potential whenever
/// the remaining units' potential is non-increasing.
pub proof fn lemma_extraction_decreases_potential(
    body_tokens: u64,
    delegate_cost: u64,
    rest_old_pot: int,
    rest_new_pot: int,
)
    requires
        body_tokens > delegate_cost,
        0 <= rest_new_pot,
        rest_new_pot <= rest_old_pot,
    ensures
        unit_potential_spec(true, body_tokens as int, delegate_cost as int) == 0,
        unit_potential_spec(false, body_tokens as int, delegate_cost as int) >= 2,
        unit_potential_spec(true, body_tokens as int, delegate_cost as int)
            < unit_potential_spec(false, body_tokens as int, delegate_cost as int),
        unit_potential_spec(true, body_tokens as int, delegate_cost as int) + rest_new_pot
            < unit_potential_spec(false, body_tokens as int, delegate_cost as int) + rest_old_pot,
{
}

/// Proof lemma: self-loops are unconditionally rejected by `would_create_cycle_spec`
/// regardless of `bound` or graph edges.
pub proof fn lemma_self_loop_always_rejected(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    bound: int,
    node: usize,
)
    ensures
        would_create_cycle_spec(src_nodes, dst_nodes, bound, node, node) == true,
{
}

/// Proof lemma: zero hop bound admits no reachability between any pair of vertices.
pub proof fn lemma_zero_bound_no_reach(
    src_nodes: Seq<usize>,
    dst_nodes: Seq<usize>,
    src: usize,
    dst: usize,
)
    ensures
        reaches_in_steps(src_nodes, dst_nodes, 0, src, dst) == false,
{
}

} // verus!
