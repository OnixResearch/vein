# Spec: Typed Kamacite Preserves & Nickel Boundary

## Purpose

Replace hand-assembled Preserves JSON and ambient host `nickel` binary lookup with Kamacite's pure zero-I/O Preserves constructors, typed `FunctionAddress` / `EvidenceChain` schemas, and pinned Nickel contract evaluator.

## ADDED Requirements

### Requirement: Strictly zero-I/O pure core boundary after Kamacite adoption

r[vein.kamacite.zero_io_core] `vein-core` MUST remain strictly zero-I/O (`unsafe_code = "forbid"`, zero `std::fs`, `std::process`, or `std::net` leakage) after adopting Kamacite's pure Preserves, `FunctionAddress`, and `EvidenceChain` types.

#### Scenario: Pure core dependency audit confirms zero I/O leakage

- GIVEN `crates/vein-core` depending on Kamacite's pure core crate with `default-features = false`
- WHEN workspace dependency and static hygiene checks execute on `vein-core`
- THEN `vein-core` MUST compile with zero `std::fs`, `std::process`, or `std::net` usage.

### Requirement: Pinned Nickel contract evaluation without ambient PATH dependency

r[vein.kamacite.pinned_nickel_eval] `vein --check-rust-nickel-drift --use-kamacite-nickel` MUST evaluate imported `let`-bound regexes inside `std.contract.from_predicate` through Kamacite's pinned Nickel evaluator without requiring `nickel` on ambient `PATH` or a manual `--evaluator-command`.

#### Scenario: Relative imported predicate regex evaluates without ambient nickel

- GIVEN a Nickel contract using `std.contract.from_predicate (fun s => std.string.is_match base.hex_pat s)` with relative imports in an environment without `nickel` on `PATH`
- WHEN `vein --check-rust-nickel-drift --use-kamacite-nickel` runs with no `--evaluator-command`
- THEN contract extraction and Rust↔Nickel drift analysis MUST succeed deterministically.

### Requirement: Compile-time schema-checked Preserves record constructors

r[vein.kamacite.typed_preserves_records] Emitted Preserves records in `FleetLeafIndex` and `crates/vein-core/src/mneme.rs` MUST be constructed through Kamacite's typed canonical constructors (`FunctionAddress`, `EvidenceChain`, and typed record builders) so invalid record tags fail at compile time rather than at runtime against `mneme`.

#### Scenario: Invalid Preserves record tag rejected at compile time

- GIVEN `FleetLeafIndex` and `mneme.rs` migrated from raw JSON maps to typed Kamacite constructors
- WHEN an unsupported `RecordKind` tag or malformed address payload is passed
- THEN the Rust type system MUST reject the construct at compile time.
