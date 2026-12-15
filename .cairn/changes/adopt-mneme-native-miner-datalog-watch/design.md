# Design: Vein as a Native Mneme External Miner

## Architecture
1. **Pure Core (`crates/vein-core/src/mneme.rs`)**:
   - Add `build_miner_proposal_v1(input: &MnemeEpistemicInput<'_>) -> Value` producing deterministic `mneme.miner-proposal.v1` documents carrying `code_unit`, `canonical_primitive`, `algorithmically_equivalent`, `strictly_weaker_than`, `rust_nickel_equivalent`, and `kamacite` receipt BLAKE3 provenance.
   - Keep `build_workspace_command` (v1) and `build_workspace_command_v2` backwards-compatible.
2. **CLI Shell (`crates/vein-cli`)**:
   - Add `--emit-mneme-miner <PATH>` (and `vein mneme-miner` adapter mode) compatible with `mneme miner`.
   - Query `mneme datalog` / `mnemed` read-only API for `--mneme-decisions` allowlists and transitive drift reports.
3. **Reactive Lattice Trigger**:
   - Use `mneme watch` bounded delta polling to trigger `workflows/fleet-convergence.ncl` only on repos affected by newly derived transitive drift or Lean-upgrade proof staleness.
