# Proposal: Adopt Mneme Native External Miner, Standing Datalog, and DBSP Watch

## Why
Live Wave 40 dogfooding against `mneme workspace commit` revealed that pushing raw workspace-command JSON forces `vein` to manually track `predecessor` revision IDs and collides when sequential runs touch the same `code_unit` entity. Meanwhile, `mneme` already provides native `mneme miner` (`mneme.miner-proposal.v1`), `mneme datalog`, `mneme watch` (DBSP delta polling), `mneme branch` (Memory PRs), and `mnemed`.

## What Changes
- Emit `mneme.miner-proposal.v1` payloads from `vein-core::mneme` and register `vein` as an external Mneme miner.
- Register `MNEME_VEIN_DATALOG_RULES` as standing `mneme datalog` rules for cross-repo transitive drift and proof-staleness invalidation.
- Wire `mneme watch` DBSP delta events into `workflows/fleet-convergence.ncl` so convergence triggers reactively when new cross-repo drift closes or proofs go stale.
- Retire brittle client-side predecessor tracking for epistemic v3 emissions once `mneme miner` handles idempotent upserts.

## Non-Goals
- Do not add `.cairn/` to `OnixResearch/mneme` (which uses OpenSpec); any Mneme-side engine changes are tracked in `mneme/openspec/changes/`.
