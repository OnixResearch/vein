# Tasks

- [x] [serial] Inspect `mneme miner --help` and `mneme.miner-proposal.v1` schema fixtures in `OnixResearch/mneme`. r[vein.mneme.miner_proposal_v1]
- [x] [serial] Implement pure zero-I/O `build_miner_proposal_v1` in `crates/vein-core/src/mneme.rs` with unit tests. r[vein.mneme.provenance_digests]
- [x] [serial] Add `--emit-mneme-miner <PATH>` in `crates/vein-cli/src/{cli.rs,render.rs,main.rs}` with fail-closed `validate_mode_flags`. r[vein.mneme.miner_proposal_v1]
- [ ] [parallel] Register `MNEME_VEIN_DATALOG_RULES` against real `mneme datalog` and verify 3-repo transitive drift inference end-to-end. r[vein.mneme.standing_datalog_watch]
- [ ] [parallel] Add `mneme watch` delta-polling hook in `workflows/fleet-convergence.ncl` and validate via `lattice import --check`. r[vein.mneme.standing_datalog_watch]
- [x] [serial] Add real-binary E2E test executing `mneme miner` on a temp vault (verifying idempotent re-runs without `invalid-predecessor`). r[vein.mneme.idempotent_runs]
