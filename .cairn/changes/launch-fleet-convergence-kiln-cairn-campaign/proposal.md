# Proposal: Autonomous Fleet Convergence Campaign & Kiln Merge-Train Gate

## Why
Live Wave 40 dogfooding of `OnixResearch/kiln` + `OnixResearch/cairn` surfaced **605 semantic drift findings (23 high-confidence weaker)** sitting in production code today. Currently consolidation and drift repair run manually one repo at a time.

## What Changes
- Enroll `workflows/fleet-convergence.ncl` across all 16 OnixResearch projects in `kiln` using `lattice` matrix fan-out + content-addressed node caching.
- Gate `kiln` merge-train on `cargo-octet seams --diff-base origin/main` + `compiler-lab` batch 3-axiom Lean audit + `kamacite` chained Preserves receipt verification.
- Run an automated fleet burn-down campaign eliminating all 23 live high-confidence weaker drifts between `kiln` and `cairn` via proof-carrying `cairn` changes carrying concrete `full_input_witness` tests and `kamacite` receipts.

## Cross-Repo Dependencies
- `OnixResearch/kiln` Cairn change `gate-merge-train-with-vein-octet-kamacite-and-fix-cairn-drift`
- `OnixResearch/lattice` Cairn change `add-matrix-fanout-and-content-addressed-node-cache`
