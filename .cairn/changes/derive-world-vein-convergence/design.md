## Proof-Carrying Self-Converging Backbone (Wave 6)

```text
Agent Commit (raw / distilled via VeinAntiUnifySound.lean --parameterize)
  --[floating tip: vein --fix-all-drift --consolidate-algo-equiv --respect-kiln-claims]-->
      1. bv_decide semantic drift + Rust<->Nickel contract tightening (RustNickelEquivCerts.lean)
      2. e-graph algo consolidation (EquivCerts.lean, VeinAlgoEquivSound.lean)
      3. idempotency + termination guaranteed by VeinAcyclicity.lean -> early cutoff on zero drift
  --[compiler-lab MIR batch audit + Kamacite chained receipt (--cert-logical-path)]-->
  --[Cairn revision-classification.ncl transfer witness + Campaign algo_equiv CAS collapse]-->
  --[Monotonic Lyapunov Ratchet (VeinRatchetAndCalls.lean) + Bisection Rollback (VeinEditsAndScanner.lean)]-->
  --[Atomic Mneme v2 predecessor tombstone + v3 epistemic publish (mneme.rs)]-->
```

### Invariants & Soundness Boundaries
1. **Idempotent Floating-Tip Convergence**: Every floating Vein derivation runs under `VeinAcyclicity.lean` acyclicity/termination bounds; re-running on its own output produces zero diff (`tree_id` early cutoff).
2. **Formal Transfer Qualification**: Cairn accepts evidence transfer across a Vein refactor ONLY when the accompanying pure-kernel Lean 4 `EquivCerts.lean` / `RustNickelEquivCerts.lean` passes offline verification (zero `sorry`/non-standard axioms via `VeinEditsAndScanner.lean` soundness scanner).
3. **Monotonic Lyapunov Ratchet**: Trunk merges MUST NOT increase `BaselineSnapshot` (`strict_blake3` / `literal_blake3` / `shape_blake3`) duplication or Rust↔Nickel contract weakness; any partial multi-edit failure triggers formally proved bisection rollback.
4. **Claim-Safe Fleet Convergence**: Cross-repo `FleetLeafIndex` consolidation always passes `--respect-kiln-claims` so Vein never edits paths actively claimed by peer swarm agents.
