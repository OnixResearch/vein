# Design: Closed-Loop Fleet Convergence Architecture

## Pipeline
1. **PR Merge-Train Gate (`kiln` + `octet`)**:
   - Every PR runs `cargo-octet seams --diff-base origin/main --fail-on-weaker-drift` (<1s) plus `compiler-lab validate vein-equiv` + `kamacite-validate validate-vein-proof-cert --compiler-lab-audit` when proof certs are touched.
2. **Nightly Matrix Convergence (`lattice` + `vein`)**:
   - `lattice` fans out `workflows/fleet-convergence.ncl` across enrolled repos with content-addressed caching keyed on git tree BLAKE3 + Lean version.
   - `vein --fix-all-drift` + `--consolidate-algo-equiv` emits verified edits, Lean 4 certs, `kamacite` receipts, and `cairn` proposals with concrete `full_input_witness` regression tests.
3. **Memory & Feedback (`mneme`)**:
   - `mneme miner` ingests verified assertions/outcomes; human rejections recorded in `mneme` feed back via `--mneme-decisions` so rejected seams are never re-proposed.
