# Spec: Compiler-Lab MIR & Hot Lean Integration

## Purpose

Enable whole-crate Cargo MIR extraction, low-latency persistent Lean 4 daemon verification, and fail-closed Tier 2 Kani escalation in `vein`.

## ADDED Requirements

### Requirement: Whole-crate Cargo MIR extraction for workspace modules

r[vein.compiler_lab.cargo_mir] `vein` MUST extract and analyze monomorphized MIR from real multi-module Cargo workspace crates (including `use crate::...` imports and external dependencies) via `compiler-lab validate vein-equiv --emit-mir-manifest <Cargo.toml> -p <CRATE>`, feeding the resulting MIR JSON into `vein_core::extract::mir_bridge` rather than restricting analysis to standalone `.rs` files.

#### Scenario: Multi-module Cargo workspace crate extracts monomorphized MIR

- GIVEN a Cargo workspace crate containing internal `use crate::...` imports and external dependencies
- WHEN `vein --use-compiler-lab-mir` runs algorithmic equivalence analysis on the crate
- THEN `vein` MUST invoke manifest-scoped `compiler-lab` MIR emission and ingest the monomorphized MIR into `mir_bridge` without standalone `rustc` module-resolution errors.

### Requirement: Persistent hot Lean 4 worker pool with identical soundness checks

r[vein.compiler_lab.hot_lean_pool] When `compiler-lab serve` is available, `vein` and `vein mcp` MUST reuse the hot Lean 4 worker pool (`Std.Tactic.BVDecide`) to dispatch equivalence and drift probes with low latency, while enforcing identical strict 3-axiom soundness checks (`propext`, `Classical.choice`, `Quot.sound`) and falling back cleanly to batch `compiler-lab validate vein-equiv --cert` or local `lean` when the daemon is unavailable.

#### Scenario: Hot Lean daemon unavailable triggers fail-closed batch fallback

- GIVEN a `vein` or `vein mcp` verification probe where no `compiler-lab serve` endpoint is reachable
- WHEN equivalence verification executes
- THEN `vein` MUST fall back to batch `compiler-lab validate vein-equiv --cert` or local `lean` while enforcing the same strict 3-axiom audit.

### Requirement: Fail-closed Tier 2 Kani proof escalation

r[vein.compiler_lab.tier2_kani_escalation] When Tier 1 Lean 4 `bv_decide` declines a slice, loop, or stateful candidate, Tier 2 Kani escalation (`--verify-kani` via `compiler-lab --kani-manifest`) MUST dispatch the corresponding `kani_proof.rs` harness and MUST fail closed if any panic-freedom or equivalence assertion fails.

#### Scenario: Failing Kani equivalence harness rejects consolidation

- GIVEN a loop or slice candidate escalated to Tier 2 Kani verification whose `kani_proof.rs` harness violates an equivalence or panic-freedom check
- WHEN `vein --verify-kani` runs the harness via `compiler-lab`
- THEN verification MUST fail closed and refuse to certify or apply the refactor.
