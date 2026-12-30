# Tasks

- [x] [serial] Land upstream `OnixResearch/compiler-lab` change `add-cargo-crate-mir-and-persistent-lean-server`. r[vein.compiler_lab.cargo_mir]
- [x] [serial] Wire `--use-compiler-lab-mir` in `crates/vein-cli` to extract whole-crate MIR for real Cargo workspaces (including `vein-core`) and feed `mir_bridge.rs`. r[vein.compiler_lab.cargo_mir]
- [ ] [parallel] Add persistent `compiler-lab serve` client with fail-closed fallback in `crates/vein-cli/src/main.rs` (done) and `mcp.rs`. r[vein.compiler_lab.hot_lean_pool]
- [ ] [parallel] Add `--verify-kani` automatic Tier 2 escalation using existing `kani_proof.rs` harnesses + `compiler-lab` runner. r[vein.compiler_lab.tier2_kani_escalation]
- [ ] [serial] Benchmark end-to-end latency on `kiln` + `cairn` proving >=10x speedup over cold `lean` spawns and real workspace MIR coverage. r[vein.compiler_lab.hot_lean_pool]
- [x] [serial] Add real-binary E2E tests in `crates/vein-cli/tests/`. r[vein.compiler_lab.cargo_mir]
