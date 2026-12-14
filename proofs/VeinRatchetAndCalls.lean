/-!
# Machine-Verified Formal Proofs of Vein's Ratchet Determinism/Monotonicity
# & Conservative Indirect-Call Acyclicity Guard

Standalone Lean 4.36.0 development (zero `sorry`, zero `admit`, zero custom `axiom`,
zero external Mathlib dependencies) formalizing two core soundness pillars of
`OnixResearch/vein`:

- **Part A — Ratchet Determinism & Monotonicity** (mirroring `crates/vein-core/src/ratchet.rs`):
  1. `snapshot_from_list_perm_invariant`: constructing a `Snapshot` from any permutation of
     input seams, cluster counts, and type clusters produces the exact same seam membership,
     max-aggregated cluster sizes, and type-cluster membership.
  2. `ratchet_passed_perm_invariant`: permuting either the baseline or current report lists
     produces the exact same `newSeams.length`, `grownClusters.length`, `newTypeClusters.length`,
     and `ratchetPassed` verdict.
  3. `ratchet_rejects_new_seam`: with `newSeamBudget = 0`, any newly introduced seam causes
     `ratchetPassed base curr 0 true = false` (zero silent regressions).
  4. `ratchet_rejects_cluster_growth`: with `failOnGrowth = true`, any baseline cluster whose
     size strictly increases causes `ratchetPassed base curr budget true = false`.
  5. `ratchet_monotone_under_resolution`: resolving seams, shrinking or preserving cluster sizes,
     and introducing no new type clusters always passes the ratchet for every budget and growth
     policy (`ratchetPassed base curr budget failOnGrowth = true`).

- **Part B — Conservative Indirect-Call Acyclicity Preservation**
  (mirroring `crates/vein-core/src/extract/planner.rs`):
  1. `conservative_indirect_call_no_runtime_reach`: given a syntactic call graph `C_syn` and true
     runtime call graph `C_run` where every hidden/dynamic edge `(u, v)` satisfies
     `hasIndirectCall u ∧ addressTaken v`, if `¬ Reach C_syn canon dup` and either
     - no function syntactically reaching `dup` (including `dup`) is address-taken, OR
     - no function syntactically reachable from `canon` (including `canon`) contains an indirect call,
     then `¬ Reach C_run canon dup`.
  2. `conservative_indirect_call_preserves_runtime_acyclic`: under the same conservative guard,
     replacing `dup`'s body with a delegating call `dup → canon` preserves true runtime
     acyclicity `Acyclic (replaceWithDelegation C_run dup canon)`.
  3. `conservative_indirect_call_no_callers_preserves_runtime_acyclic`: corollary when `dup` has
     no syntactic callers, where `¬ addressTaken dup` alone discharges the backward guard.
  4. `indirect_call_guard_symmetric_flip`: soundness of flipping delegation direction to
     `canon → dup` when `dup → canon` is rejected.
-/

namespace VeinRatchetAndCalls

/-! ## Part A: Ratchet Determinism & Monotonicity -/

/-- Decidable membership test over a finite list. -/
def listContains {α : Type} [DecidableEq α] : List α → α → Bool
  | [], _ => false
  | y :: ys, x => if y = x then true else listContains ys x

/-- Order-independent max aggregation for `(key, count)` cluster records,
    modeling `max_insert` in `crates/vein-core/src/ratchet.rs`. -/
def maxCountFor {C : Type} [DecidableEq C] (c : C) : List (C × Nat) → Nat
  | [] => 0
  | (k, n) :: rest =>
    if k = c then Nat.max n (maxCountFor c rest) else maxCountFor c rest

/-- Deduplicate a list while preserving the exact set of elements. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if listContains xs x then dedup xs else x :: dedup xs

/-- Finite content-addressed snapshot of an analysis report. -/
structure Snapshot (K C T : Type) where
  seams : List K
  clusters : List (C × Nat)
  typeClusters : List T

/-- Construct a `Snapshot` from raw report lists (in any discovery order). -/
def Snapshot.fromLists {K C T : Type}
    (seams : List K) (clusters : List (C × Nat)) (typeClusters : List T) : Snapshot K C T :=
  { seams := seams, clusters := clusters, typeClusters := typeClusters }

/-- Whether seam fingerprint `k` is recorded in `snap`. -/
def Snapshot.hasSeam {K C T : Type} [DecidableEq K] (snap : Snapshot K C T) (k : K) : Bool :=
  listContains snap.seams k

/-- Max-aggregated member count of cluster `c` in `snap` (`0` if absent). -/
def Snapshot.clusterSize {K C T : Type} [DecidableEq C] (snap : Snapshot K C T) (c : C) : Nat :=
  maxCountFor c snap.clusters

/-- Whether structural type cluster `t` is recorded in `snap`. -/
def Snapshot.hasTypeCluster {K C T : Type} [DecidableEq T] (snap : Snapshot K C T) (t : T) : Bool :=
  listContains snap.typeClusters t

/-- Structured CI ratchet verdict mirroring `RatchetDiff` in `ratchet.rs`. -/
structure RatchetVerdict (K C T : Type) where
  newSeams : List K
  grownClusters : List C
  newTypeClusters : List T
  passed : Bool

/-- Evaluate `curr` against `base` under `(newSeamBudget, failOnGrowth)`. -/
def evalRatchet {K C T : Type} [DecidableEq K] [DecidableEq C] [DecidableEq T]
    (base curr : Snapshot K C T) (newSeamBudget : Nat) (failOnGrowth : Bool) :
    RatchetVerdict K C T :=
  let newSeams := (dedup curr.seams).filter (fun s => !base.hasSeam s)
  let grownClusters :=
    (dedup (curr.clusters.map Prod.fst)).filter (fun c =>
      decide (base.clusterSize c > 0 ∧ curr.clusterSize c > base.clusterSize c))
  let newTypeClusters := (dedup curr.typeClusters).filter (fun t => !base.hasTypeCluster t)
  let passed :=
    decide (newSeams.length ≤ newSeamBudget)
      && (!failOnGrowth || grownClusters.isEmpty)
      && newTypeClusters.isEmpty
  { newSeams := newSeams
    grownClusters := grownClusters
    newTypeClusters := newTypeClusters
    passed := passed }

/-- Boolean CI pass/fail verdict of the duplication ratchet. -/
def ratchetPassed {K C T : Type} [DecidableEq K] [DecidableEq C] [DecidableEq T]
    (base curr : Snapshot K C T) (newSeamBudget : Nat) (failOnGrowth : Bool) : Bool :=
  (evalRatchet base curr newSeamBudget failOnGrowth).passed

/-! ### Helper Lemmas for Membership, Max Aggregation & Deduplication -/

private theorem listContains_eq_true_iff {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    listContains xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [listContains]
  | cons y ys ih =>
    simp only [listContains, List.mem_cons]
    by_cases h : y = x
    · subst h
      simp
    · have hNe : x ≠ y := fun hEq => h hEq.symm
      simp [h, hNe, ih]

private theorem listContains_eq_false_iff {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    listContains xs x = false ↔ x ∉ xs := by
  constructor
  · intro h hMem
    have hTrue : listContains xs x = true := (listContains_eq_true_iff xs x).2 hMem
    rw [h] at hTrue
    cases hTrue
  · intro hNotMem
    cases hVal : listContains xs x with
    | false => rfl
    | true => exact False.elim (hNotMem ((listContains_eq_true_iff xs x).1 hVal))

private theorem listContains_perm {α : Type} [DecidableEq α] {xs ys : List α}
    (hPerm : List.Perm xs ys) (x : α) :
    listContains xs x = listContains ys x := by
  cases hx : listContains xs x with
  | true =>
    have hMemX : x ∈ xs := (listContains_eq_true_iff xs x).1 hx
    have hMemY : x ∈ ys := hPerm.mem_iff.mp hMemX
    exact ((listContains_eq_true_iff ys x).2 hMemY).symm
  | false =>
    have hNotX : x ∉ xs := (listContains_eq_false_iff xs x).1 hx
    have hNotY : x ∉ ys := fun hMemY => hNotX (hPerm.mem_iff.mpr hMemY)
    exact ((listContains_eq_false_iff ys x).2 hNotY).symm

private theorem maxCountFor_perm {C : Type} [DecidableEq C] (c : C)
    {xs ys : List (C × Nat)} (hPerm : List.Perm xs ys) :
    maxCountFor c xs = maxCountFor c ys := by
  induction hPerm with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | mk k n =>
      simp only [maxCountFor]
      by_cases h : k = c
      · simp [h, ih]
      · simp [h, ih]
  | swap a b l =>
    cases a with
    | mk ka na =>
      cases b with
      | mk kb nb =>
        simp only [maxCountFor]
        by_cases hka : ka = c <;> by_cases hkb : kb = c
        · simp only [hka, hkb, ↓reduceIte, Nat.max_def]
          split <;> split <;> (try split) <;> (try split) <;> omega
        · simp [hka, hkb]
        · simp [hka, hkb]
        · simp [hka, hkb]
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

private theorem mem_dedup_iff {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : listContains ys y = true
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      have hy : y ∈ ys := (listContains_eq_true_iff ys y).1 h
      constructor
      · intro hMem; exact Or.inr hMem
      · intro hOr
        cases hOr with
        | inl hEq => subst hEq; exact hy
        | inr hMem => exact hMem
    · have hFalse : listContains ys y = false := by
        cases hVal : listContains ys y with
        | false => rfl
        | true => exact False.elim (h hVal)
      simp [hFalse, ih]

private theorem nodup_dedup {α : Type} [DecidableEq α] (xs : List α) :
    (dedup xs).Nodup := by
  induction xs with
  | nil =>
    simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : listContains ys y = true
    · simp [h, ih]
    · have hFalse : listContains ys y = false := by
        cases hVal : listContains ys y with
        | false => rfl
        | true => exact False.elim (h hVal)
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hMem
      have hInYs : y ∈ ys := (mem_dedup_iff ys y).1 hMem
      exact (listContains_eq_false_iff ys y).1 hFalse hInYs

private theorem perm_of_nodup_same_mem {α : Type} [DecidableEq α] {xs ys : List α}
    (hNoDupX : xs.Nodup) (hNoDupY : ys.Nodup) (hMem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    List.Perm xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y ys' =>
      have hInNil : y ∈ ([] : List α) := (hMem y).2 (by simp)
      cases hInNil
  | cons x xs' ih =>
    rw [List.nodup_cons] at hNoDupX
    rcases hNoDupX with ⟨hxNotIn, hNoDupX'⟩
    have hxInY : x ∈ ys := (hMem x).1 (by simp)
    have hPermY : List.Perm ys (x :: ys.erase x) := List.perm_cons_erase hxInY
    have hNoDupErase : (ys.erase x).Nodup := by
      have hNoDupCons : (x :: ys.erase x).Nodup := hPermY.nodup_iff.mp hNoDupY
      exact (List.nodup_cons.mp hNoDupCons).2
    have hxNotInErase : x ∉ ys.erase x := by
      have hNoDupCons : (x :: ys.erase x).Nodup := hPermY.nodup_iff.mp hNoDupY
      exact (List.nodup_cons.mp hNoDupCons).1
    have hSubMem : ∀ a, a ∈ xs' ↔ a ∈ ys.erase x := by
      intro a
      constructor
      · intro ha
        have haNe : a ≠ x := fun hEq => hxNotIn (hEq ▸ ha)
        have haInY : a ∈ ys := (hMem a).1 (List.mem_cons_of_mem x ha)
        have haInCons : a ∈ x :: ys.erase x := hPermY.mem_iff.mp haInY
        cases List.mem_cons.mp haInCons with
        | inl hEq => exact False.elim (haNe hEq)
        | inr hIn => exact hIn
      · intro ha
        have haNe : a ≠ x := fun hEq => hxNotInErase (hEq ▸ ha)
        have haInY : a ∈ ys := hPermY.mem_iff.mpr (List.mem_cons_of_mem x ha)
        have haInCons : a ∈ x :: xs' := (hMem a).2 haInY
        cases List.mem_cons.mp haInCons with
        | inl hEq => exact False.elim (haNe hEq)
        | inr hIn => exact hIn
    have hTailPerm : List.Perm xs' (ys.erase x) := ih hNoDupX' hNoDupErase hSubMem
    exact (List.Perm.cons x hTailPerm).trans hPermY.symm

private theorem dedup_perm_of_perm {α : Type} [DecidableEq α] {xs ys : List α}
    (hPerm : List.Perm xs ys) : List.Perm (dedup xs) (dedup ys) := by
  apply perm_of_nodup_same_mem (nodup_dedup xs) (nodup_dedup ys)
  intro a
  rw [mem_dedup_iff, mem_dedup_iff]
  exact hPerm.mem_iff

private theorem mem_fst_of_maxCountFor_pos {C : Type} [DecidableEq C] (c : C)
    (xs : List (C × Nat)) (hPos : maxCountFor c xs > 0) :
    c ∈ xs.map Prod.fst := by
  induction xs with
  | nil =>
    simp [maxCountFor] at hPos
  | cons hd tl ih =>
    cases hd with
    | mk k n =>
      simp only [maxCountFor] at hPos
      simp only [List.map_cons, List.mem_cons]
      by_cases h : k = c
      · exact Or.inl h.symm
      · simp [h] at hPos
        exact Or.inr (ih hPos)

private theorem length_pos_of_mem {α : Type} {xs : List α} {x : α} (hMem : x ∈ xs) :
    0 < xs.length := by
  cases xs with
  | nil => cases hMem
  | cons _ _ => simp

private theorem isEmpty_eq_of_length_eq {α : Type} {xs ys : List α}
    (hLen : xs.length = ys.length) : xs.isEmpty = ys.isEmpty := by
  cases xs <;> cases ys <;> simp_all

private theorem isEmpty_eq_false_of_mem {α : Type} {xs : List α} {x : α} (hMem : x ∈ xs) :
    xs.isEmpty = false := by
  cases xs with
  | nil => cases hMem
  | cons _ _ => rfl

private theorem filter_eq_nil_of_all_false {α : Type} (xs : List α) (p : α → Bool)
    (hAll : ∀ x, x ∈ xs → p x = false) :
    xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : p y = false := hAll y (by simp)
    have hys : ys.filter p = [] := ih (fun x hx => hAll x (List.mem_cons_of_mem y hx))
    simp [List.filter, hy, hys]

private theorem filter_congr_pred {α : Type} (xs : List α) (p q : α → Bool)
    (hEq : ∀ x, p x = q x) :
    xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [List.filter, hEq y, ih]

/-! ### Core Ratchet Theorems -/

/-- **Theorem A1 (Snapshot Permutation Invariance)**:
    Constructing a `Snapshot` from any permutation of input seams, cluster records, and
    type-cluster hashes yields the exact same seam membership predicate, cluster sizes,
    and type-cluster membership predicate. -/
theorem snapshot_from_list_perm_invariant {K C T : Type}
    [DecidableEq K] [DecidableEq C] [DecidableEq T]
    {s1 s2 : List K} {c1 c2 : List (C × Nat)} {t1 t2 : List T}
    (hSeams : List.Perm s1 s2)
    (hClusters : List.Perm c1 c2)
    (hTypes : List.Perm t1 t2) :
    (∀ k, (Snapshot.fromLists s1 c1 t1).hasSeam k = (Snapshot.fromLists s2 c2 t2).hasSeam k) ∧
    (∀ c, (Snapshot.fromLists s1 c1 t1).clusterSize c = (Snapshot.fromLists s2 c2 t2).clusterSize c) ∧
    (∀ t, (Snapshot.fromLists s1 c1 t1).hasTypeCluster t = (Snapshot.fromLists s2 c2 t2).hasTypeCluster t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact listContains_perm hSeams k
  · intro c
    exact maxCountFor_perm c hClusters
  · intro t
    exact listContains_perm hTypes t

/-- **Theorem A1b (End-to-End Ratchet Verdict Permutation Invariance)**:
    Permuting the input lists of either `base` or `curr` leaves the counts of new seams,
    grown clusters, and new type clusters — and the boolean `ratchetPassed` verdict —
    completely unchanged. -/
theorem ratchet_passed_perm_invariant {K C T : Type}
    [DecidableEq K] [DecidableEq C] [DecidableEq T]
    {b1 b2 curr1 curr2 : Snapshot K C T}
    (hbS : List.Perm b1.seams b2.seams)
    (hbC : List.Perm b1.clusters b2.clusters)
    (hbT : List.Perm b1.typeClusters b2.typeClusters)
    (hcS : List.Perm curr1.seams curr2.seams)
    (hcC : List.Perm curr1.clusters curr2.clusters)
    (hcT : List.Perm curr1.typeClusters curr2.typeClusters)
    (budget : Nat) (failOnGrowth : Bool) :
    (evalRatchet b1 curr1 budget failOnGrowth).newSeams.length =
      (evalRatchet b2 curr2 budget failOnGrowth).newSeams.length ∧
    (evalRatchet b1 curr1 budget failOnGrowth).grownClusters.length =
      (evalRatchet b2 curr2 budget failOnGrowth).grownClusters.length ∧
    (evalRatchet b1 curr1 budget failOnGrowth).newTypeClusters.length =
      (evalRatchet b2 curr2 budget failOnGrowth).newTypeClusters.length ∧
    ratchetPassed b1 curr1 budget failOnGrowth =
      ratchetPassed b2 curr2 budget failOnGrowth := by
  have hSeamPred : ∀ s, (!b1.hasSeam s) = (!b2.hasSeam s) := by
    intro s
    simp [Snapshot.hasSeam, listContains_perm hbS s]
  have hClusterPred : ∀ c,
      decide (b1.clusterSize c > 0 ∧ curr1.clusterSize c > b1.clusterSize c) =
      decide (b2.clusterSize c > 0 ∧ curr2.clusterSize c > b2.clusterSize c) := by
    intro c
    simp [Snapshot.clusterSize, maxCountFor_perm c hbC, maxCountFor_perm c hcC]
  have hTypePred : ∀ t, (!b1.hasTypeCluster t) = (!b2.hasTypeCluster t) := by
    intro t
    simp [Snapshot.hasTypeCluster, listContains_perm hbT t]
  have hNewSeamsPerm :
      List.Perm
        ((dedup curr1.seams).filter (fun s => !b1.hasSeam s))
        ((dedup curr2.seams).filter (fun s => !b2.hasSeam s)) := by
    rw [filter_congr_pred (dedup curr1.seams) _ _ hSeamPred]
    exact (dedup_perm_of_perm hcS).filter _
  have hGrownPerm :
      List.Perm
        ((dedup (curr1.clusters.map Prod.fst)).filter (fun c =>
          decide (b1.clusterSize c > 0 ∧ curr1.clusterSize c > b1.clusterSize c)))
        ((dedup (curr2.clusters.map Prod.fst)).filter (fun c =>
          decide (b2.clusterSize c > 0 ∧ curr2.clusterSize c > b2.clusterSize c))) := by
    rw [filter_congr_pred (dedup (curr1.clusters.map Prod.fst)) _ _ hClusterPred]
    exact (dedup_perm_of_perm (hcC.map Prod.fst)).filter _
  have hNewTypesPerm :
      List.Perm
        ((dedup curr1.typeClusters).filter (fun t => !b1.hasTypeCluster t))
        ((dedup curr2.typeClusters).filter (fun t => !b2.hasTypeCluster t)) := by
    rw [filter_congr_pred (dedup curr1.typeClusters) _ _ hTypePred]
    exact (dedup_perm_of_perm hcT).filter _
  have hLenS : ((dedup curr1.seams).filter (fun s => !b1.hasSeam s)).length =
      ((dedup curr2.seams).filter (fun s => !b2.hasSeam s)).length := hNewSeamsPerm.length_eq
  have hLenG : ((dedup (curr1.clusters.map Prod.fst)).filter (fun c =>
      decide (b1.clusterSize c > 0 ∧ curr1.clusterSize c > b1.clusterSize c))).length =
      ((dedup (curr2.clusters.map Prod.fst)).filter (fun c =>
      decide (b2.clusterSize c > 0 ∧ curr2.clusterSize c > b2.clusterSize c))).length :=
    hGrownPerm.length_eq
  have hLenT : ((dedup curr1.typeClusters).filter (fun t => !b1.hasTypeCluster t)).length =
      ((dedup curr2.typeClusters).filter (fun t => !b2.hasTypeCluster t)).length :=
    hNewTypesPerm.length_eq
  have hEmptyG :
      ((dedup (curr1.clusters.map Prod.fst)).filter (fun c =>
        decide (b1.clusterSize c > 0 ∧ curr1.clusterSize c > b1.clusterSize c))).isEmpty =
      ((dedup (curr2.clusters.map Prod.fst)).filter (fun c =>
        decide (b2.clusterSize c > 0 ∧ curr2.clusterSize c > b2.clusterSize c))).isEmpty :=
    isEmpty_eq_of_length_eq hLenG
  have hEmptyT :
      ((dedup curr1.typeClusters).filter (fun t => !b1.hasTypeCluster t)).isEmpty =
      ((dedup curr2.typeClusters).filter (fun t => !b2.hasTypeCluster t)).isEmpty :=
    isEmpty_eq_of_length_eq hLenT
  refine ⟨hLenS, hLenG, hLenT, ?_⟩
  simp only [ratchetPassed, evalRatchet, hLenS, hEmptyG, hEmptyT]

/-- **Theorem A2 (Zero Silent Seam Regressions)**:
    With `newSeamBudget = 0`, if any seam `s` is absent from `base` and present in `curr`,
    the ratchet fails (`ratchetPassed base curr 0 true = false`). -/
theorem ratchet_rejects_new_seam {K C T : Type}
    [DecidableEq K] [DecidableEq C] [DecidableEq T]
    (base curr : Snapshot K C T)
    (hNew : ∃ s, base.hasSeam s = false ∧ curr.hasSeam s = true) :
    ratchetPassed base curr 0 true = false := by
  rcases hNew with ⟨s, hBaseFalse, hCurrTrue⟩
  have hInCurr : s ∈ curr.seams := (listContains_eq_true_iff curr.seams s).1 hCurrTrue
  have hInDedup : s ∈ dedup curr.seams := (mem_dedup_iff curr.seams s).2 hInCurr
  have hInNew : s ∈ (dedup curr.seams).filter (fun k => !base.hasSeam k) := by
    rw [List.mem_filter]
    exact ⟨hInDedup, by simp [hBaseFalse]⟩
  have hPos : 0 < ((dedup curr.seams).filter (fun k => !base.hasSeam k)).length :=
    length_pos_of_mem hInNew
  have hNotLe : ¬ (((dedup curr.seams).filter (fun k => !base.hasSeam k)).length ≤ 0) := by
    omega
  simp [ratchetPassed, evalRatchet, hNotLe]

/-- **Theorem A3 (Cluster Growth Rejection)**:
    With `failOnGrowth = true`, if any baseline cluster `c` (`base.clusterSize c > 0`)
    strictly grows (`curr.clusterSize c > base.clusterSize c`), the ratchet fails
    regardless of `newSeamBudget`. -/
theorem ratchet_rejects_cluster_growth {K C T : Type}
    [DecidableEq K] [DecidableEq C] [DecidableEq T]
    (base curr : Snapshot K C T) (budget : Nat)
    (hGrown : ∃ c, base.clusterSize c > 0 ∧ curr.clusterSize c > base.clusterSize c) :
    ratchetPassed base curr budget true = false := by
  rcases hGrown with ⟨c, hBasePos, hCurrGt⟩
  have hCurrPos : curr.clusterSize c > 0 := Nat.lt_trans hBasePos hCurrGt
  have hInKeys : c ∈ curr.clusters.map Prod.fst :=
    mem_fst_of_maxCountFor_pos c curr.clusters hCurrPos
  have hInDedup : c ∈ dedup (curr.clusters.map Prod.fst) :=
    (mem_dedup_iff (curr.clusters.map Prod.fst) c).2 hInKeys
  have hInGrown :
      c ∈ (dedup (curr.clusters.map Prod.fst)).filter (fun k =>
        decide (base.clusterSize k > 0 ∧ curr.clusterSize k > base.clusterSize k)) := by
    rw [List.mem_filter]
    exact ⟨hInDedup, by simp [hBasePos, hCurrGt]⟩
  have hNotEmpty :
      ((dedup (curr.clusters.map Prod.fst)).filter (fun k =>
        decide (base.clusterSize k > 0 ∧ curr.clusterSize k > base.clusterSize k))).isEmpty =
      false := isEmpty_eq_false_of_mem hInGrown
  simp only [ratchetPassed, evalRatchet, hNotEmpty]
  simp

/-- **Theorem A3b (New Type Cluster Rejection)**:
    Introducing any structural type cluster not present in `base` causes the ratchet to fail. -/
theorem ratchet_rejects_new_type_cluster {K C T : Type}
    [DecidableEq K] [DecidableEq C] [DecidableEq T]
    (base curr : Snapshot K C T) (budget : Nat) (failOnGrowth : Bool)
    (hNewType : ∃ t, base.hasTypeCluster t = false ∧ curr.hasTypeCluster t = true) :
    ratchetPassed base curr budget failOnGrowth = false := by
  rcases hNewType with ⟨t, hBaseFalse, hCurrTrue⟩
  have hInCurr : t ∈ curr.typeClusters := (listContains_eq_true_iff curr.typeClusters t).1 hCurrTrue
  have hInDedup : t ∈ dedup curr.typeClusters := (mem_dedup_iff curr.typeClusters t).2 hInCurr
  have hInNew : t ∈ (dedup curr.typeClusters).filter (fun k => !base.hasTypeCluster k) := by
    rw [List.mem_filter]
    exact ⟨hInDedup, by simp [hBaseFalse]⟩
  have hNotEmpty :
      ((dedup curr.typeClusters).filter (fun k => !base.hasTypeCluster k)).isEmpty = false :=
    isEmpty_eq_false_of_mem hInNew
  simp [ratchetPassed, evalRatchet, hNotEmpty]

/-- **Theorem A4 (Monotonicity Under Resolution)**:
    If `curr` only resolves seams (`curr.hasSeam s = true → base.hasSeam s = true`),
    never grows any cluster (`curr.clusterSize c ≤ base.clusterSize c`), and introduces
    no new type clusters (`curr.hasTypeCluster t = true → base.hasTypeCluster t = true`),
    then the ratchet always passes for every budget and growth policy. -/
theorem ratchet_monotone_under_resolution {K C T : Type}
    [DecidableEq K] [DecidableEq C] [DecidableEq T]
    (base curr : Snapshot K C T) (budget : Nat) (failOnGrowth : Bool)
    (hSeams : ∀ s, curr.hasSeam s = true → base.hasSeam s = true)
    (hClusters : ∀ c, curr.clusterSize c ≤ base.clusterSize c)
    (hTypes : ∀ t, curr.hasTypeCluster t = true → base.hasTypeCluster t = true) :
    ratchetPassed base curr budget failOnGrowth = true := by
  have hNewSeamsNil : (dedup curr.seams).filter (fun s => !base.hasSeam s) = [] := by
    apply filter_eq_nil_of_all_false
    intro s hs
    have hMemCurr : s ∈ curr.seams := (mem_dedup_iff curr.seams s).1 hs
    have hCurrTrue : curr.hasSeam s = true := (listContains_eq_true_iff curr.seams s).2 hMemCurr
    have hBaseTrue : base.hasSeam s = true := hSeams s hCurrTrue
    simp [hBaseTrue]
  have hGrownNil :
      (dedup (curr.clusters.map Prod.fst)).filter (fun c =>
        decide (base.clusterSize c > 0 ∧ curr.clusterSize c > base.clusterSize c)) = [] := by
    apply filter_eq_nil_of_all_false
    intro c _
    have hLe : curr.clusterSize c ≤ base.clusterSize c := hClusters c
    have hNotGt : ¬ (curr.clusterSize c > base.clusterSize c) := by omega
    simp [hNotGt]
  have hNewTypesNil : (dedup curr.typeClusters).filter (fun t => !base.hasTypeCluster t) = [] := by
    apply filter_eq_nil_of_all_false
    intro t ht
    have hMemCurr : t ∈ curr.typeClusters := (mem_dedup_iff curr.typeClusters t).1 ht
    have hCurrTrue : curr.hasTypeCluster t = true :=
      (listContains_eq_true_iff curr.typeClusters t).2 hMemCurr
    have hBaseTrue : base.hasTypeCluster t = true := hTypes t hCurrTrue
    simp [hBaseTrue]
  simp only [ratchetPassed, evalRatchet, hNewSeamsNil, hGrownNil, hNewTypesNil]
  simp

/-- **Corollary A5 (Reflexivity)**:
    Comparing any snapshot against itself always passes the ratchet. -/
theorem ratchet_reflexive {K C T : Type}
    [DecidableEq K] [DecidableEq C] [DecidableEq T]
    (snap : Snapshot K C T) (budget : Nat) (failOnGrowth : Bool) :
    ratchetPassed snap snap budget failOnGrowth = true :=
  ratchet_monotone_under_resolution snap snap budget failOnGrowth
    (fun _ h => h)
    (fun _ => Nat.le_refl _)
    (fun _ h => h)


/-! ## Part B: Conservative Indirect-Call Acyclicity Theorem -/

/-- A directed call graph over function/vertex type `V`. -/
abbrev Graph (V : Type) := V → V → Prop

/-- Non-empty transitive reachability (in ≥ 1 directed edge) in `G`. -/
inductive Reach {V : Type} (G : Graph V) : V → V → Prop where
  | step {u v : V} : G u v → Reach G u v
  | trans {u v w : V} : Reach G u v → Reach G v w → Reach G u w

/-- A directed graph is acyclic iff no vertex can reach itself in one or more edges. -/
def Acyclic {V : Type} (G : Graph V) : Prop :=
  ∀ u : V, ¬ Reach G u u

/-- Replace all outgoing edges of `dup` with a single delegating edge `dup → canon`,
    leaving every other vertex's outgoing edges unchanged. -/
def replaceWithDelegation {V : Type} (G : Graph V) (dup canon : V) : Graph V :=
  fun u v => (u ≠ dup ∧ G u v) ∨ (u = dup ∧ v = canon)

private theorem reach_delegation_cases {V : Type} {G : Graph V} {dup canon u v : V}
    (h : Reach (replaceWithDelegation G dup canon) u v) :
    Reach G u v ∨ ((u = dup ∨ Reach G u dup) ∧ (v = canon ∨ Reach G canon v)) := by
  induction h with
  | step e =>
    rcases e with ⟨_, hG⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Reach.step hG)
    · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with hG1 | ⟨hu, hv1⟩
    · rcases ih2 with hG2 | ⟨hv2, hw⟩
      · exact Or.inl (Reach.trans hG1 hG2)
      · cases hv2 with
        | inl hEq => subst hEq; exact Or.inr ⟨Or.inr hG1, hw⟩
        | inr hR => exact Or.inr ⟨Or.inr (Reach.trans hG1 hR), hw⟩
    · rcases ih2 with hG2 | ⟨_, hw⟩
      · cases hv1 with
        | inl hEq => subst hEq; exact Or.inr ⟨hu, Or.inr hG2⟩
        | inr hR => exact Or.inr ⟨hu, Or.inr (Reach.trans hR hG2)⟩
      · exact Or.inr ⟨hu, hw⟩

/-- Core delegation acyclicity preservation theorem (self-contained). -/
theorem delegation_preserves_acyclic {V : Type} (G : Graph V) (dup canon : V)
    (hAcyclic : Acyclic G) (hNe : dup ≠ canon) (hNoReach : ¬ Reach G canon dup) :
    Acyclic (replaceWithDelegation G dup canon) := by
  intro u huu
  cases reach_delegation_cases huu with
  | inl hG => exact hAcyclic u hG
  | inr hPair =>
    rcases hPair with ⟨huDup, hCanonU⟩
    cases huDup with
    | inl hEq =>
      subst hEq
      cases hCanonU with
      | inl hEq2 => exact hNe hEq2
      | inr hR => exact hNoReach hR
    | inr hUDup =>
      cases hCanonU with
      | inl hEq =>
        subst hEq
        exact hNoReach hUDup
      | inr hCanonU' =>
        exact hNoReach (Reach.trans hCanonU' hUDup)

/-- **Forward Soundness Lemma**:
    If every hidden runtime edge `(u, v)` (`C_run u v ∧ ¬ C_syn u v`) requires
    `hasIndirectCall u`, and no vertex syntactically reachable from `u` (including `u`)
    contains an indirect call, then every runtime path starting at `u` is purely syntactic. -/
theorem reach_run_to_syn_of_no_indirect_from {V : Type}
    {C_syn C_run : Graph V} {hasIndirectCall addressTaken : V → Prop}
    (hHidden : ∀ u v, C_run u v → ¬ C_syn u v → hasIndirectCall u ∧ addressTaken v)
    {u v : V} (hRun : Reach C_run u v)
    (hNoInd : ∀ w, (w = u ∨ Reach C_syn u w) → ¬ hasIndirectCall w) :
    Reach C_syn u v := by
  induction hRun with
  | @step a b hEdge =>
    by_cases hSyn : C_syn a b
    · exact Reach.step hSyn
    · have hIndA : hasIndirectCall a := (hHidden a b hEdge hSyn).1
      exact False.elim (hNoInd a (Or.inl rfl) hIndA)
  | @trans a m b _ _ ih1 ih2 =>
    have hSynAM : Reach C_syn a m := ih1 hNoInd
    have hNoIndM : ∀ w, (w = m ∨ Reach C_syn m w) → ¬ hasIndirectCall w := by
      intro w hw
      cases hw with
      | inl hEq =>
        subst hEq
        exact hNoInd w (Or.inr hSynAM)
      | inr hMW =>
        exact hNoInd w (Or.inr (Reach.trans hSynAM hMW))
    have hSynMB : Reach C_syn m b := ih2 hNoIndM
    exact Reach.trans hSynAM hSynMB

/-- **Backward Soundness Lemma**:
    If every hidden runtime edge `(u, v)` (`C_run u v ∧ ¬ C_syn u v`) requires
    `addressTaken v`, and no vertex syntactically reaching `v` (including `v`) has its
    address taken, then every runtime path ending at `v` is purely syntactic. -/
theorem reach_run_to_syn_of_no_addr_taken_to {V : Type}
    {C_syn C_run : Graph V} {hasIndirectCall addressTaken : V → Prop}
    (hHidden : ∀ u v, C_run u v → ¬ C_syn u v → hasIndirectCall u ∧ addressTaken v)
    {u v : V} (hRun : Reach C_run u v)
    (hNoAddr : ∀ y, (y = v ∨ Reach C_syn y v) → ¬ addressTaken y) :
    Reach C_syn u v := by
  induction hRun with
  | @step a b hEdge =>
    by_cases hSyn : C_syn a b
    · exact Reach.step hSyn
    · have hAddrB : addressTaken b := (hHidden a b hEdge hSyn).2
      exact False.elim (hNoAddr b (Or.inl rfl) hAddrB)
  | @trans a m b _ _ ih1 ih2 =>
    have hSynMB : Reach C_syn m b := ih2 hNoAddr
    have hNoAddrM : ∀ y, (y = m ∨ Reach C_syn y m) → ¬ addressTaken y := by
      intro y hy
      cases hy with
      | inl hEq =>
        subst hEq
        exact hNoAddr y (Or.inr hSynMB)
      | inr hYM =>
        exact hNoAddr y (Or.inr (Reach.trans hYM hSynMB))
    have hSynAM : Reach C_syn a m := ih1 hNoAddrM
    exact Reach.trans hSynAM hSynMB

/-- **Theorem B1 (No Hidden Runtime Back-Reach Under Conservative Guard)**:
    Given syntactic call graph `C_syn ⊆ C_run` where every hidden/dynamic edge `(u, v)`
    satisfies `hasIndirectCall u ∧ addressTaken v`:
    if `¬ Reach C_syn canon dup` AND either
    - no function syntactically reaching `dup` (including `dup`) is address-taken, OR
    - no function syntactically reachable from `canon` (including `canon`) makes an indirect call,
    then `canon` cannot reach `dup` in the true runtime call graph `C_run`. -/
theorem conservative_indirect_call_no_runtime_reach {V : Type}
    (C_syn C_run : Graph V) (hasIndirectCall addressTaken : V → Prop)
    (dup canon : V)
    (_hSub : ∀ u v, C_syn u v → C_run u v)
    (hHidden : ∀ u v, C_run u v → ¬ C_syn u v → hasIndirectCall u ∧ addressTaken v)
    (hNoSyn : ¬ Reach C_syn canon dup)
    (hGuard :
      (∀ y, (y = dup ∨ Reach C_syn y dup) → ¬ addressTaken y) ∨
      (∀ w, (w = canon ∨ Reach C_syn canon w) → ¬ hasIndirectCall w)) :
    ¬ Reach C_run canon dup := by
  intro hRun
  cases hGuard with
  | inl hNoAddr =>
    exact hNoSyn (reach_run_to_syn_of_no_addr_taken_to hHidden hRun hNoAddr)
  | inr hNoInd =>
    exact hNoSyn (reach_run_to_syn_of_no_indirect_from hHidden hRun hNoInd)

/-- **Theorem B2 (Conservative Indirect-Call Acyclicity Preservation)**:
    Under `Acyclic C_run`, `dup ≠ canon`, `¬ Reach C_syn canon dup`, and the conservative
    indirect-call guard (either no address-taken syntactic ancestor of `dup`, or no indirect
    call syntactically reachable from `canon`), `canon` cannot reach `dup` at runtime and
    replacing `dup`'s body with a delegating call `dup → canon` preserves true runtime
    acyclicity `Acyclic (replaceWithDelegation C_run dup canon)`. -/
theorem conservative_indirect_call_preserves_runtime_acyclic {V : Type}
    (C_syn C_run : Graph V) (hasIndirectCall addressTaken : V → Prop)
    (dup canon : V)
    (hSub : ∀ u v, C_syn u v → C_run u v)
    (hHidden : ∀ u v, C_run u v → ¬ C_syn u v → hasIndirectCall u ∧ addressTaken v)
    (hAcyclic : Acyclic C_run)
    (hNe : dup ≠ canon)
    (hNoSyn : ¬ Reach C_syn canon dup)
    (hGuard :
      (∀ y, (y = dup ∨ Reach C_syn y dup) → ¬ addressTaken y) ∨
      (∀ w, (w = canon ∨ Reach C_syn canon w) → ¬ hasIndirectCall w)) :
    ¬ Reach C_run canon dup ∧ Acyclic (replaceWithDelegation C_run dup canon) := by
  have hNoRun : ¬ Reach C_run canon dup :=
    conservative_indirect_call_no_runtime_reach
      C_syn C_run hasIndirectCall addressTaken dup canon hSub hHidden hNoSyn hGuard
  exact ⟨hNoRun, delegation_preserves_acyclic C_run dup canon hAcyclic hNe hNoRun⟩

private theorem no_reach_into_of_no_in_edge {V : Type} {G : Graph V} {dst : V}
    (hNoIn : ∀ x, ¬ G x dst) {u : V} (h : Reach G u dst) : False := by
  have hAux : ∀ {a b : V}, Reach G a b → b = dst → False := by
    intro a b hP
    induction hP with
    | step e =>
      intro hEq
      subst hEq
      exact hNoIn _ e
    | trans _ _ _ ih2 =>
      intro hEq
      exact ih2 hEq
  exact hAux h rfl

/-- **Corollary B3 (Leaf-Duplicate Specialization)**:
    When `dup` has no syntactic callers (`∀ y, ¬ C_syn y dup`), checking `¬ addressTaken dup`
    alone (without backward traversal) suffices to discharge the conservative guard. -/
theorem conservative_indirect_call_no_callers_preserves_runtime_acyclic {V : Type}
    (C_syn C_run : Graph V) (hasIndirectCall addressTaken : V → Prop)
    (dup canon : V)
    (hSub : ∀ u v, C_syn u v → C_run u v)
    (hHidden : ∀ u v, C_run u v → ¬ C_syn u v → hasIndirectCall u ∧ addressTaken v)
    (hAcyclic : Acyclic C_run)
    (hNe : dup ≠ canon)
    (hNoSyn : ¬ Reach C_syn canon dup)
    (hNoCallers : ∀ y, ¬ C_syn y dup)
    (hSimpleGuard :
      ¬ addressTaken dup ∨
      (∀ w, (w = canon ∨ Reach C_syn canon w) → ¬ hasIndirectCall w)) :
    ¬ Reach C_run canon dup ∧ Acyclic (replaceWithDelegation C_run dup canon) := by
  apply conservative_indirect_call_preserves_runtime_acyclic
    C_syn C_run hasIndirectCall addressTaken dup canon hSub hHidden hAcyclic hNe hNoSyn
  cases hSimpleGuard with
  | inl hNotAddr =>
    left
    intro y hy
    cases hy with
    | inl hEq => subst hEq; exact hNotAddr
    | inr hReach => exact False.elim (no_reach_into_of_no_in_edge hNoCallers hReach)
  | inr hNoInd =>
    exact Or.inr hNoInd

/-- **Theorem B4 (Safe Direction-Flip Soundness)**:
    When `dup → canon` is rejected due to a potential indirect-call cycle, flipping
    delegation to `canon → dup` preserves true runtime acyclicity whenever `¬ Reach C_syn dup canon`
    and the conservative guard holds with `(canon, dup)` swapped. -/
theorem indirect_call_guard_symmetric_flip {V : Type}
    (C_syn C_run : Graph V) (hasIndirectCall addressTaken : V → Prop)
    (dup canon : V)
    (hSub : ∀ u v, C_syn u v → C_run u v)
    (hHidden : ∀ u v, C_run u v → ¬ C_syn u v → hasIndirectCall u ∧ addressTaken v)
    (hAcyclic : Acyclic C_run)
    (hNe : dup ≠ canon)
    (hNoSynFlip : ¬ Reach C_syn dup canon)
    (hFlipGuard :
      (∀ y, (y = canon ∨ Reach C_syn y canon) → ¬ addressTaken y) ∨
      (∀ w, (w = dup ∨ Reach C_syn dup w) → ¬ hasIndirectCall w)) :
    ¬ Reach C_run dup canon ∧ Acyclic (replaceWithDelegation C_run canon dup) :=
  conservative_indirect_call_preserves_runtime_acyclic
    C_syn C_run hasIndirectCall addressTaken canon dup hSub hHidden hAcyclic hNe.symm
    hNoSynFlip hFlipGuard

end VeinRatchetAndCalls
