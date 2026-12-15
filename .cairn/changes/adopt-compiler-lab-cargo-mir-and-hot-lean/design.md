# Design: Whole-Crate MIR + Hot Lean 4 Client + Tiered Escalation

## Architecture
1. **Whole-Crate MIR Ingestion**:
   - Add `--use-compiler-lab-mir` in `vein-cli` invoking `compiler-lab validate vein-equiv --emit-mir-manifest <Cargo.toml> -p <CRATE>` and feeding the resulting monomorphized MIR JSON into `vein_core::extract::mir_bridge`.
2. **Hot Lean 4 Client**:
   - Detect running `compiler-lab serve` socket/stdio endpoint in `crates/vein-cli/src/main.rs` to dispatch Lean 4 equivalence & drift probes in <30ms, falling back cleanly to batch `compiler-lab validate vein-equiv --cert ...` or local `lean`.
3. **Tiered Verification Ladder**:
   - Tier 1: Persistent Lean 4 (strict 3 axioms: `propext`, `Classical.choice`, `Quot.sound`).
   - Tier 2: Auto-dispatch `kani_proof.rs` harnesses via `compiler-lab --kani-manifest` when Tier 1 returns unsupported for slices/loops.
   - Tier 3: Emit and verify `vermilion_proof.rs` Verus obligations for unbounded recursive/stateful equivalence.
