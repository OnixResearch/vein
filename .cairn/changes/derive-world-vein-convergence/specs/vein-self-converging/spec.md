# Wave 6: Vein Proof-Carrying Self-Converging Codebases Specification Delta

## Purpose

Fuse Vein's formally proved Lean 4 refactoring, e-graph consolidation, `bv_decide` drift repair, Rust↔Nickel equivalence, cross-repo `FleetLeafIndex`, Mneme v2/v3 epistemic tombstones, and monotonic ratchet into the Derive-the-World derivation pipeline.

## ADDED Requirements

### Requirement: Floating Vein tip derivations converge idempotently with pure-kernel Lean 4 certs

r[derive.vein.floating_tips] Running `vein --fix-all-drift` and `vein --consolidate-algo-equiv` as floating `mantle-vcs` tips MUST terminate idempotently (`VeinAcyclicity.lean`), pass the Lean soundness scanner (`VeinEditsAndScanner.lean`), emit Kamacite-chained cert receipts (`--cert-logical-path`), and hit BLAKE3 early cutoff when re-executed on its own output.

### Requirement: Vein equivalence proofs power algorithmic frontier deduplication and Cairn evidence transfer

r[derive.vein.semantic_cutoff_transfer] Pure-kernel `EquivCerts.lean` witnesses and 3-tier structural fingerprints (`strict_blake3`, `literal_blake3`, `shape_blake3`) MUST enable `campaign` CAS collapse of algorithmically equivalent agent branches and qualify Cairn `revision-classification.ncl` evidence transfer without redundant re-testing.

### Requirement: Capture-avoiding anti-unification distills multi-file agent diffs into compact recipes

r[derive.vein.anti_unify_distill] `anti_unify.rs` / `lean_anti_unify.rs` (`VeinAntiUnifySound.lean`) MUST factor repetitive multi-file edits across Rust, Nickel, Lean, Verus, Python, and TypeScript into parameterized helpers + minimal `pijul_residual` deltas preserving exact output `tree_id`.

### Requirement: Rust↔Nickel drift gates and cross-repo `FleetLeafIndex` convergence respect live Kiln claims

r[derive.vein.rust_nickel_fleet] `--fail-on-weaker-rust-nickel-drift` MUST fail closed whenever a Nickel contract weakens relative to its Rust validator, and cross-repo `FleetLeafIndex` consolidation (`workflows/fleet-convergence.ncl`) MUST always honor `--respect-kiln-claims`.

### Requirement: Vein commits bind Mneme v2/v3 tombstones and enforce a monotonic Lyapunov trunk ratchet

r[derive.vein.mneme_tombstone_chain] Every healed drift or consolidated seam MUST emit a deterministic Mneme v2 `record_with_predecessor` tombstone and v3 epistemic record linked to its `drv_id` and Kamacite receipt digest.

r[derive.vein.lyapunov_bisect] Kiln's Derivation Replay Train MUST reject commits that regress Vein's monotonic `BaselineSnapshot` ratchet (`VeinRatchetAndCalls.lean`) and isolate partial multi-hunk verification failures via `VeinEditsAndScanner.lean` bisection rollback.
