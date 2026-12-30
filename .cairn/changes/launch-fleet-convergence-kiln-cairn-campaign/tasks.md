# Tasks

- [ ] [serial] Triage and classify all 23 live high-confidence weaker drifts found between `OnixResearch/kiln` and `OnixResearch/cairn`. r[vein.fleet.weaker_drift_gate]
- [ ] [serial] Apply proof-carrying repairs with `vein --fix-all-drift --apply --verify-compiler-lab --emit-kamacite-receipt` and land via `kiln`/`cairn` PRs until `hc_weaker == 0`. r[vein.fleet.proof_carrying_consolidation]
- [ ] [parallel] Wire `lattice` matrix fan-out and content-addressed caching in `workflows/fleet-convergence.ncl`. r[vein.fleet.cached_matrix_fanout]
- [ ] [serial] Enroll `workflows/fleet-convergence.ncl` in `kiln` across all OnixResearch repositories and enable the merge-train `cargo-octet seams --diff-base` + `kamacite` receipt gate. r[vein.fleet.weaker_drift_gate]
- [ ] [serial] Verify end-to-end nightly dry-run and confirm 0 unverified weaker drifts can pass merge-train. r[vein.fleet.proof_carrying_consolidation]
