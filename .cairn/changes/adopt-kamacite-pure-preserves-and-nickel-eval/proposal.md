# Proposal: Adopt Zero-I/O Kamacite Preserves Core and Pinned Nickel Evaluator

## Why
Live Wave 40 dogfooding exposed two boundary flaws:
1. `crates/vein-core/src/mneme.rs` hand-assembles untyped Preserves JSON maps (`{ "t": "record", ... }`), which allowed invalid `RecordKind` tags (`observation`/`outcome`) to compile and fail only against the real `mneme` binary.
2. `kamacite-validate export-nickel-contracts` fails with `command nickel is unavailable` unless callers manually pass `--evaluator-command`, and `std.contract.from_predicate` lambdas cannot be serialized by raw `nickel export`.

## What Changes
- Depend on Kamacite's pure zero-I/O Preserves / `FunctionAddress` / `EvidenceChain` crate/feature in `vein-core` (preserving `vein-core`'s strict zero-I/O invariant).
- Replace hand-coded Preserves JSON helpers in `crates/vein-core/src/mneme.rs` and `FunctionAddress` seeds in `FleetLeafIndex` with Kamacite's typed canonical constructors.
- Consume Kamacite's pinned Nickel evaluator and hybrid `from_predicate` contract exporter so `--use-kamacite-nickel` works out of the box without manual `--evaluator-command` plumbing.

## Cross-Repo Dependency
- Upstream implementation tracked in `OnixResearch/kamacite` Cairn change `add-pinned-nickel-eval-and-pure-preserves-core`.
