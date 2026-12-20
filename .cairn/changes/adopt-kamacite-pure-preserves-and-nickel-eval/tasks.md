# Tasks

- [x] Land upstream `OnixResearch/kamacite` change `add-pinned-nickel-eval-and-pure-preserves-core`.
- [ ] Add zero-I/O `kamacite` core dependency to `crates/vein-core` (verify zero `std::fs`/`std::process`/`std::net` leakage).
- [ ] Migrate `FleetLeafIndex` function addresses and `mneme.rs` Preserves record builders to typed Kamacite constructors.
- [x] Update `--use-kamacite-nickel` E2E tests to cover `std.contract.from_predicate (fun s => std.string.is_match base.hex_pat s)` with relative imports and zero manual `--evaluator-command`.
- [ ] Verify `cargo clippy --all-targets -- -D warnings`, `cargo test --all-targets`, and `nix flake check`.
