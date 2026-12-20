# Tasks

- [x] Land upstream `OnixResearch/compiler-lab` change `add-cargo-crate-mir-and-persistent-lean-server`.
- [x] Wire `--use-compiler-lab-mir` in `crates/vein-cli` to extract whole-crate MIR for real Cargo workspaces (including `vein-core`) and feed `mir_bridge.rs`.
- [ ] Add persistent `compiler-lab serve` client with fail-closed fallback in `crates/vein-cli/src/main.rs` (done) and `mcp.rs`.
- [ ] Add `--verify-kani` automatic Tier 2 escalation using existing `kani_proof.rs` harnesses + `compiler-lab` runner.
- [ ] Benchmark end-to-end latency on `kiln` + `cairn` proving >=10x speedup over cold `lean` spawns and real workspace MIR coverage.
- [x] Add real-binary E2E tests in `crates/vein-cli/tests/`.
