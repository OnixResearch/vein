# Spec: Mneme Native Miner Integration

## Purpose

Integrate `vein` as a native external Mneme miner emitting `mneme.miner-proposal.v1` documents with revision-pinned provenance, idempotent upserts, standing Datalog transitive-drift queries, and DBSP watch triggers.

## ADDED Requirements

### Requirement: Canonical `mneme.miner-proposal.v1` emission

r[vein.mneme.miner_proposal_v1] `vein` MUST emit valid deterministic `mneme.miner-proposal.v1` documents via pure zero-I/O `vein-core::mneme::build_miner_proposal_v1` and `--emit-mneme-miner <PATH>` that are accepted directly by the real `mneme miner` CLI.

#### Scenario: Real `mneme miner` ingests emitted proposal document

- GIVEN a `vein` analysis run producing `--emit-mneme-miner <PATH>` output
- WHEN `mneme miner` runs against a Mneme vault with that proposal document
- THEN `mneme miner` MUST validate and ingest the proposal without schema errors.

### Requirement: Idempotent repeated runs without client predecessor collisions

r[vein.mneme.idempotent_runs] Repeated `vein` runs over overlapping repositories MUST succeed idempotently in the same Mneme vault without client-side predecessor tracking or `invalid-predecessor` collisions.

#### Scenario: Back-to-back runs over the same repository succeed cleanly

- GIVEN a Mneme vault that has already ingested a `vein` miner proposal for a repository
- WHEN `vein` runs again over an overlapping set of `code_unit` entities and submits the new proposal via `mneme miner`
- THEN ingestion MUST succeed idempotently with zero `invalid-predecessor` failures.

### Requirement: Revision-pinned provenance and chained audit BLAKE3 digests

r[vein.mneme.provenance_digests] Every emitted epistemic assertion (`code_unit`, `canonical_primitive`, `algorithmically_equivalent`, `strictly_weaker_than`, `rust_nickel_equivalent`) MUST carry revision-pinned source provenance and optional `kamacite` receipt plus `compiler-lab` audit BLAKE3 digests.

#### Scenario: Emitted drift assertion carries full provenance and receipt digest

- GIVEN a verified `strictly_weaker_than` finding backed by a `kamacite` receipt and `compiler-lab` audit
- WHEN `build_miner_proposal_v1` constructs the proposal payload
- THEN the emitted assertion MUST include the revision-pinned source location and the BLAKE3 digests of both receipts.

### Requirement: Deterministic standing Datalog transitive drift and watch triggers

r[vein.mneme.standing_datalog_watch] Standing `mneme datalog` queries (`MNEME_VEIN_DATALOG_RULES`) MUST derive multi-hop cross-repo transitive drift and Lean-toolchain proof staleness deterministically, and `mneme watch` bounded delta polling MUST trigger `workflows/fleet-convergence.ncl` only for affected repositories.

#### Scenario: Multi-hop transitive drift triggers targeted convergence workflow

- GIVEN three repositories registered in a Mneme vault with standing `MNEME_VEIN_DATALOG_RULES`
- WHEN a newly ingested drift assertion closes a multi-hop transitive weaker-drift path or invalidates a Lean proof
- THEN `mneme datalog` MUST derive the transitive finding deterministically and `mneme watch` MUST emit a delta naming only the affected repositories.
