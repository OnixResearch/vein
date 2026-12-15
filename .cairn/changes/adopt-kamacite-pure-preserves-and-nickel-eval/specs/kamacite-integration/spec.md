# Spec: Typed Kamacite Preserves & Nickel Boundary

## Requirements
- `vein-core` MUST remain strictly zero-I/O after adopting Kamacite's pure Preserves / `FunctionAddress` / `EvidenceChain` types.
- `vein --check-rust-nickel-drift --use-kamacite-nickel` MUST evaluate imported `let`-bound regexes inside `std.contract.from_predicate` without requiring `nickel` on ambient `PATH`.
- Emitted Preserves records MUST be type-checked at compile time against canonical schema constructors.
