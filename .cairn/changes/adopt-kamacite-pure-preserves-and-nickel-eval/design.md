# Design: Typed Kamacite Preserves Boundary in vein-core

## Architecture
1. **Zero-I/O Dependency Hygiene**:
   - Consume `kamacite-envelope-core` (or `kamacite-core` with `default-features = false`, verified zero-I/O and `unsafe_code = "forbid"`) in `crates/vein-core`.
2. **Typed Function Identity & Evidence Chains**:
   - Replace ad-hoc `kamacite:fn:...` strings in `FleetLeafIndex` and `mneme.rs` with Kamacite's canonical `FunctionAddress`.
   - Build `EvidenceChain` records linking source BLAKE3 envelopes, Lean/Kani audits, and post-edit verification receipts with compile-time schema guarantees.
3. **Zero-Config Sandboxed Nickel Evaluation**:
   - Remove host-path guessing in `crates/vein-cli/src/main.rs::resolve_nickel_binary` once `kamacite-validate` bundles/auto-resolves its pinned Nix Nickel evaluator and handles `std.contract.from_predicate` bindings referencing imported/`let`-bound regexes.
