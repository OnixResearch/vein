# Proposal: Adopt Whole-Crate Cargo MIR, Hot Lean 4 Daemon, and Tier 2/3 Escalation

## Why
Live Wave 40 dogfooding showed `compiler-lab validate vein-equiv --emit-mir crates/vein-core/src/vein_shared.rs` fails on real workspace modules with `use crate::...` because it invokes standalone `rustc --crate-type lib`. Additionally, every Lean 4 invocation pays a ~1-2s `import Std.Tactic.BVDecide` cold start, preventing <30ms live verification during editing, and functions with loops/slices/mutation fall outside pure `bv_decide`.

## What Changes
- Consume whole-crate Cargo MIR (`compiler-lab validate vein-equiv --manifest-path Cargo.toml -p <crate>`) inside `vein --find-algo-equiv` and `--consolidate-algo-equiv`.
- Connect `vein-cli` and `vein mcp` to `compiler-lab serve` (persistent Lean 4 worker pool with hot `Std.Tactic.BVDecide` environment) with automatic CLI fallback.
- Wire automatic Tier 2 (`kani_proof.rs` via `compiler-lab`) and Tier 3 (`vermilion_proof.rs` via `vermilion`) proof escalation when Tier 1 Lean 4 `bv_decide` declines a stateful/loop/slice candidate.

## Cross-Repo Dependency
- Upstream implementation tracked in `OnixResearch/compiler-lab` Cairn change `add-cargo-crate-mir-and-persistent-lean-server`.
