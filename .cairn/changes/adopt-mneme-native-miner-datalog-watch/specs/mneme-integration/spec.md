# Spec: Mneme Native Miner Integration

## Requirements
- `vein` MUST emit valid `mneme.miner-proposal.v1` documents accepted by the real `mneme miner` CLI.
- Repeated `vein` runs over overlapping repositories MUST succeed idempotently in the same Mneme vault without client-side predecessor collisions.
- Every emitted epistemic assertion MUST carry revision-pinned source provenance and optional `kamacite` receipt + `compiler-lab` audit BLAKE3 digests.
- Standing `mneme datalog` queries MUST derive multi-hop cross-repo transitive drift and Lean-toolchain proof staleness deterministically.
