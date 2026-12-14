/-!
# Machine-Verified Formal Proof of Vein's Anti-Circularity, Termination & Idempotency

Standalone Lean 4.36.0 development (zero `sorry`, zero `admit`, zero custom `axiom`,
zero external Mathlib dependencies) formalizing the five core safety guarantees of
`OnixResearch/vein`'s automated code-extraction engine:

1. **Import-DAG Acyclicity Preservation** (`import_dag_preserves_acyclic`,
   `import_dag_cycle_if_back_reach`): hoisting shared code into a module `t` preserves
   import-graph acyclicity if and only if no consumer reaches `t` back via `t`'s imports
   (and `t` neither consumes itself nor imports itself, nor reaches consumers, nor is
   reached from its imports).
2. **Delegation Call-Graph Acyclicity Preservation** (`delegation_preserves_acyclic`,
   `delegation_cycle_if_back_reach`): replacing a duplicate function `dup`'s body with
   a delegating call to `canon` preserves call-graph acyclicity whenever `dup ≠ canon`
   and `canon` cannot reach `dup`.
3. **Termination / No Infinite Wrapper-Stacking** (`extraction_step_decreases_potential`,
   `extraction_terminates`, `extraction_bounded_steps`, `no_infinite_extraction_chain`):
   every valid extraction step strictly decreases a `Nat`-valued Lyapunov potential,
   making the step relation well-founded and bounding every extraction sequence by
   `potential s₀`.
4. **Strict 2-Pass Idempotency / Fixpoint** (`two_pass_fixpoint`,
   `apply_pass_decreases_potential`): after one extraction pass rewrites all extractable
   clone groups into terminal wrappers and places canonical bodies in `target`, Pass 2
   plans `[]`.
5. **Soundness & Completeness of the Executable Decidable Cycle Guard**
   (`bfs_guard_sound`, `would_create_cycle_sound`, `can_reach_iff_reach`,
   `delegation_with_bfs_guard_preserves_acyclic`): the concrete computable BFS reachability
   checker over finite edge lists is sound (and complete) for all vertices `< bound`,
   bridging the executable Rust cycle guard directly to Theorem 2.
-/

namespace VeinAcyclicity

/-! ## Section 0: Core Graph & Reachability Model -/

/-- A directed graph over vertex type `V` represented as a binary edge relation. -/
abbrev Graph (V : Type) := V → V → Prop

/-- Non-empty transitive closure (reachability in ≥ 1 edge) of a directed graph `G`. -/
inductive Reach {V : Type} (G : Graph V) : V → V → Prop where
  | step {u v : V} : G u v → Reach G u v
  | trans {u v w : V} : Reach G u v → Reach G v w → Reach G u w

/-- Reflexive-transitive closure (reachability in ≥ 0 edges) of a directed graph `G`. -/
inductive ReachRefl {V : Type} (G : Graph V) : V → V → Prop where
  | refl (u : V) : ReachRefl G u u
  | step {u v w : V} : G u v → ReachRefl G v w → ReachRefl G u w

/-- A directed graph is acyclic iff no vertex can reach itself in one or more edges. -/
def Acyclic {V : Type} (G : Graph V) : Prop :=
  ∀ u : V, ¬ Reach G u u

theorem Reach.of_sub {V : Type} {G H : Graph V}
    (hSub : ∀ u v, G u v → H u v) {u v : V} (h : Reach G u v) : Reach H u v := by
  induction h with
  | step e => exact Reach.step (hSub _ _ e)
  | trans _ _ ih1 ih2 => exact Reach.trans ih1 ih2

theorem ReachRefl.trans {V : Type} {G : Graph V} {u v w : V}
    (h1 : ReachRefl G u v) (h2 : ReachRefl G v w) : ReachRefl G u w := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact ReachRefl.step e (ih h2)

theorem Reach.to_refl {V : Type} {G : Graph V} {u v : V} (h : Reach G u v) : ReachRefl G u v := by
  induction h with
  | step e => exact ReachRefl.step e (ReachRefl.refl _)
  | trans _ _ ih1 ih2 => exact ReachRefl.trans ih1 ih2

theorem ReachRefl.eq_or_reach {V : Type} {G : Graph V} {u v : V}
    (h : ReachRefl G u v) : u = v ∨ Reach G u v := by
  induction h with
  | refl => exact Or.inl rfl
  | step e _ ih =>
    cases ih with
    | inl hEq => subst hEq; exact Or.inr (Reach.step e)
    | inr hR => exact Or.inr (Reach.trans (Reach.step e) hR)

theorem ReachRefl.of_eq_or_reach {V : Type} {G : Graph V} {u v : V}
    (h : u = v ∨ Reach G u v) : ReachRefl G u v := by
  cases h with
  | inl hEq => subst hEq; exact ReachRefl.refl _
  | inr hR => exact hR.to_refl

theorem Reach.trans_refl_left {V : Type} {G : Graph V} {u v w : V}
    (h1 : ReachRefl G u v) (h2 : Reach G v w) : Reach G u w := by
  cases h1.eq_or_reach with
  | inl hEq => subst hEq; exact h2
  | inr hR => exact Reach.trans hR h2

theorem Reach.trans_refl_right {V : Type} {G : Graph V} {u v w : V}
    (h1 : Reach G u v) (h2 : ReachRefl G v w) : Reach G u w := by
  cases h2.eq_or_reach with
  | inl hEq => subst hEq; exact h1
  | inr hR => exact Reach.trans h1 hR

/-! ## Section 1: Theorem 1 — Import-DAG Acyclicity Preservation -/

/-- Add edges for a shared module `t`: every consumer module `c` imports `t` (`c → t`),
    and `t` imports every dependency `d` in `targetImports` (`t → d`), preserving all
    pre-existing import edges in `G`. -/
def addSharedModule {V : Type} (G : Graph V) (t : V)
    (consumers targetImports : V → Prop) : Graph V :=
  fun u v => G u v ∨ (consumers u ∧ v = t) ∨ (u = t ∧ targetImports v)

private def ReachesTarget {V : Type} (G : Graph V) (t : V) (consumers : V → Prop) (u : V) : Prop :=
  ReachRefl G u t ∨ ∃ c, ReachRefl G u c ∧ consumers c

private def CanEnterTarget {V : Type} (G : Graph V) (t : V) (consumers : V → Prop) (u : V) : Prop :=
  Reach G u t ∨ ∃ c, ReachRefl G u c ∧ consumers c

private def TargetReaches {V : Type} (G : Graph V) (t : V) (targetImports : V → Prop) (v : V) : Prop :=
  ReachRefl G t v ∨ ∃ d, targetImports d ∧ ReachRefl G d v

private def CanExitTarget {V : Type} (G : Graph V) (t : V) (targetImports : V → Prop) (v : V) : Prop :=
  Reach G t v ∨ ∃ d, targetImports d ∧ ReachRefl G d v

private theorem canEnter_to_reaches {V : Type} {G : Graph V} {t : V} {consumers : V → Prop} {u : V}
    (h : CanEnterTarget G t consumers u) : ReachesTarget G t consumers u := by
  cases h with
  | inl hR => exact Or.inl hR.to_refl
  | inr hC => exact Or.inr hC

private theorem canExit_to_targetReaches {V : Type} {G : Graph V} {t : V} {targetImports : V → Prop} {v : V}
    (h : CanExitTarget G t targetImports v) : TargetReaches G t targetImports v := by
  cases h with
  | inl hR => exact Or.inl hR.to_refl
  | inr hD => exact Or.inr hD

private theorem reachesTarget_of_reach_left {V : Type} {G : Graph V} {t : V} {consumers : V → Prop}
    {u v : V} (huv : Reach G u v) (hv : ReachesTarget G t consumers v) :
    CanEnterTarget G t consumers u := by
  cases hv with
  | inl hvt => exact Or.inl (Reach.trans_refl_right huv hvt)
  | inr hC =>
    rcases hC with ⟨c, hvc, hc⟩
    exact Or.inr ⟨c, ReachRefl.trans huv.to_refl hvc, hc⟩

private theorem targetReaches_of_reach_right {V : Type} {G : Graph V} {t : V} {targetImports : V → Prop}
    {v w : V} (hv : TargetReaches G t targetImports v) (hvw : Reach G v w) :
    CanExitTarget G t targetImports w := by
  cases hv with
  | inl htv => exact Or.inl (Reach.trans_refl_left htv hvw)
  | inr hD =>
    rcases hD with ⟨d, hd, hdv⟩
    exact Or.inr ⟨d, hd, ReachRefl.trans hdv hvw.to_refl⟩

private theorem no_exit_and_enter {V : Type} {G : Graph V} {t : V}
    {consumers targetImports : V → Prop}
    (hAcyclic : Acyclic G)
    (hNoTargetToConsumer : ∀ c, consumers c → ¬ Reach G t c)
    (hNoImportToTarget : ∀ d, targetImports d → ¬ Reach G d t)
    (hNoBackReach : ∀ d c, targetImports d → consumers c → d ≠ c ∧ ¬ Reach G d c)
    {v : V} (hExit : CanExitTarget G t targetImports v)
    (hEnter : CanEnterTarget G t consumers v) : False := by
  cases hExit with
  | inl htv =>
    cases hEnter with
    | inl hvt => exact hAcyclic t (Reach.trans htv hvt)
    | inr hC =>
      rcases hC with ⟨c, hvc, hc⟩
      exact hNoTargetToConsumer c hc (Reach.trans_refl_right htv hvc)
  | inr hD =>
    rcases hD with ⟨d, hd, hdv⟩
    cases hEnter with
    | inl hvt =>
      exact hNoImportToTarget d hd (Reach.trans_refl_left hdv hvt)
    | inr hC =>
      rcases hC with ⟨c, hvc, hc⟩
      have hdc : ReachRefl G d c := ReachRefl.trans hdv hvc
      have ⟨hne, hnr⟩ := hNoBackReach d c hd hc
      cases hdc.eq_or_reach with
      | inl hEq => exact hne hEq
      | inr hR => exact hnr hR

private theorem no_enter_self {V : Type} {G : Graph V} {t : V} {consumers : V → Prop}
    (hAcyclic : Acyclic G)
    (hNotSelfConsumer : ¬ consumers t)
    (hNoTargetToConsumer : ∀ c, consumers c → ¬ Reach G t c)
    (h : CanEnterTarget G t consumers t) : False := by
  cases h with
  | inl htt => exact hAcyclic t htt
  | inr hC =>
    rcases hC with ⟨c, htc, hc⟩
    cases htc.eq_or_reach with
    | inl hEq => subst hEq; exact hNotSelfConsumer hc
    | inr hR => exact hNoTargetToConsumer c hc hR

private theorem no_exit_self {V : Type} {G : Graph V} {t : V} {targetImports : V → Prop}
    (hAcyclic : Acyclic G)
    (hNotSelfImport : ∀ d, targetImports d → d ≠ t)
    (hNoImportToTarget : ∀ d, targetImports d → ¬ Reach G d t)
    (h : CanExitTarget G t targetImports t) : False := by
  cases h with
  | inl htt => exact hAcyclic t htt
  | inr hD =>
    rcases hD with ⟨d, hd, hdt⟩
    cases hdt.eq_or_reach with
    | inl hEq => exact hNotSelfImport d hd hEq
    | inr hR => exact hNoImportToTarget d hd hR

private theorem reach_addSharedModule_cases {V : Type} {G : Graph V} {t : V}
    {consumers targetImports : V → Prop}
    (hAcyclic : Acyclic G)
    (hNoTargetToConsumer : ∀ c, consumers c → ¬ Reach G t c)
    (hNoImportToTarget : ∀ d, targetImports d → ¬ Reach G d t)
    (hNoBackReach : ∀ d c, targetImports d → consumers c → d ≠ c ∧ ¬ Reach G d c)
    {u v : V} (h : Reach (addSharedModule G t consumers targetImports) u v) :
    Reach G u v ∨
      (ReachesTarget G t consumers u ∧ CanExitTarget G t targetImports v) ∨
      (CanEnterTarget G t consumers u ∧ TargetReaches G t targetImports v) := by
  induction h with
  | step e =>
    rcases e with hG | ⟨hc, rfl⟩ | ⟨rfl, hd⟩
    · exact Or.inl (Reach.step hG)
    · exact Or.inr (Or.inr ⟨Or.inr ⟨_, ReachRefl.refl _, hc⟩, Or.inl (ReachRefl.refl _)⟩)
    · exact Or.inr (Or.inl ⟨Or.inl (ReachRefl.refl _), Or.inr ⟨_, hd, ReachRefl.refl _⟩⟩)
  | trans _ _ ih1 ih2 =>
    rcases ih1 with hG1 | ⟨hRT1, hExit1⟩ | ⟨hEnter1, hTR1⟩
    · rcases ih2 with hG2 | ⟨hRT2, hExit2⟩ | ⟨hEnter2, hTR2⟩
      · exact Or.inl (Reach.trans hG1 hG2)
      · exact Or.inr (Or.inl ⟨canEnter_to_reaches (reachesTarget_of_reach_left hG1 hRT2), hExit2⟩)
      · exact Or.inr (Or.inr ⟨reachesTarget_of_reach_left hG1 (canEnter_to_reaches hEnter2), hTR2⟩)
    · rcases ih2 with hG2 | ⟨_, hExit2⟩ | ⟨hEnter2, _⟩
      · exact Or.inr (Or.inl ⟨hRT1, targetReaches_of_reach_right (canExit_to_targetReaches hExit1) hG2⟩)
      · exact Or.inr (Or.inl ⟨hRT1, hExit2⟩)
      · exact False.elim (no_exit_and_enter hAcyclic hNoTargetToConsumer hNoImportToTarget hNoBackReach hExit1 hEnter2)
    · rcases ih2 with hG2 | ⟨_, hExit2⟩ | ⟨_, hTR2⟩
      · exact Or.inr (Or.inr ⟨hEnter1, canExit_to_targetReaches (targetReaches_of_reach_right hTR1 hG2)⟩)
      · exact Or.inr (Or.inl ⟨canEnter_to_reaches hEnter1, hExit2⟩)
      · exact Or.inr (Or.inr ⟨hEnter1, hTR2⟩)

/-- **Theorem 1 (Import-DAG Acyclicity Preservation)**:
    Adding a shared module `t` imported by `consumers` and importing `targetImports`
    preserves acyclicity of `G` whenever:
    - `G` is acyclic,
    - `t` is not in `consumers` and `t` is not in `targetImports`,
    - `t` cannot reach any consumer in `G`,
    - no dependency of `t` can reach `t` in `G`, and
    - no dependency of `t` equals or can reach any consumer in `G`. -/
theorem import_dag_preserves_acyclic {V : Type} (G : Graph V) (t : V)
    (consumers targetImports : V → Prop)
    (hAcyclic : Acyclic G)
    (hNotSelfConsumer : ¬ consumers t)
    (hNotSelfImport : ∀ d, targetImports d → d ≠ t)
    (hNoTargetToConsumer : ∀ c, consumers c → ¬ Reach G t c)
    (hNoImportToTarget : ∀ d, targetImports d → ¬ Reach G d t)
    (hNoBackReach : ∀ d c, targetImports d → consumers c → d ≠ c ∧ ¬ Reach G d c) :
    Acyclic (addSharedModule G t consumers targetImports) := by
  intro u huu
  have hCases := reach_addSharedModule_cases hAcyclic hNoTargetToConsumer hNoImportToTarget hNoBackReach huu
  rcases hCases with hG | ⟨hRT, hExit⟩ | ⟨hEnter, hTR⟩
  · exact hAcyclic u hG
  · cases hRT with
    | inl hut =>
      cases hut.eq_or_reach with
      | inl hEq => subst hEq; exact no_exit_self hAcyclic hNotSelfImport hNoImportToTarget hExit
      | inr hR => exact no_exit_and_enter hAcyclic hNoTargetToConsumer hNoImportToTarget hNoBackReach hExit (Or.inl hR)
    | inr hC =>
      exact no_exit_and_enter hAcyclic hNoTargetToConsumer hNoImportToTarget hNoBackReach hExit (Or.inr hC)
  · cases hTR with
    | inl htu =>
      cases htu.eq_or_reach with
      | inl hEq => subst hEq; exact no_enter_self hAcyclic hNotSelfConsumer hNoTargetToConsumer hEnter
      | inr hR => exact no_exit_and_enter hAcyclic hNoTargetToConsumer hNoImportToTarget hNoBackReach (Or.inl hR) hEnter
    | inr hD =>
      exact no_exit_and_enter hAcyclic hNoTargetToConsumer hNoImportToTarget hNoBackReach (Or.inr hD) hEnter

/-- **Theorem 1 (Corollary for a Fresh Shared Module)**:
    When `t` is a brand-new module with no pre-existing incoming or outgoing edges in `G`,
    acyclicity preservation reduces to `Acyclic G`, `¬ consumers t`, `¬ targetImports t`,
    and `∀ d c, targetImports d → consumers c → d ≠ c ∧ ¬ Reach G d c`. -/
theorem import_dag_preserves_acyclic_fresh {V : Type} (G : Graph V) (t : V)
    (consumers targetImports : V → Prop)
    (hAcyclic : Acyclic G)
    (hFreshOut : ∀ u, ¬ G t u)
    (hFreshIn : ∀ u, ¬ G u t)
    (hNotSelfConsumer : ¬ consumers t)
    (hNotSelfImport : ∀ d, targetImports d → d ≠ t)
    (hNoBackReach : ∀ d c, targetImports d → consumers c → d ≠ c ∧ ¬ Reach G d c) :
    Acyclic (addSharedModule G t consumers targetImports) := by
  have hNoOut : ∀ u, ¬ Reach G t u := by
    intro u hR
    have hAux : ∀ {a b : V}, Reach G a b → a = t → False := by
      intro a b hP
      induction hP with
      | step e => intro hEq; subst hEq; exact hFreshOut _ e
      | trans _ _ ih1 _ => intro hEq; exact ih1 hEq
    exact hAux hR rfl
  have hNoIn : ∀ u, ¬ Reach G u t := by
    intro u hR
    have hAux : ∀ {a b : V}, Reach G a b → b = t → False := by
      intro a b hP
      induction hP with
      | step e => intro hEq; subst hEq; exact hFreshIn _ e
      | trans _ _ _ ih2 => intro hEq; exact ih2 hEq
    exact hAux hR rfl
  exact import_dag_preserves_acyclic G t consumers targetImports
    hAcyclic hNotSelfConsumer hNotSelfImport
    (fun c _ => hNoOut c) (fun d _ => hNoIn d) hNoBackReach

/-- **Theorem 1 (Converse — Back-Reach Implies Cycle)**:
    If any dependency `d` of `t` equals or can reach any consumer `c` in `G`, then
    `addSharedModule G t consumers targetImports` contains a cycle through `t`. -/
theorem import_dag_cycle_if_back_reach {V : Type} (G : Graph V) (t : V)
    (consumers targetImports : V → Prop)
    (hBack : ∃ c d, consumers c ∧ targetImports d ∧ (d = c ∨ Reach G d c)) :
    ¬ Acyclic (addSharedModule G t consumers targetImports) := by
  intro hAcyc
  rcases hBack with ⟨c, d, hc, hd, hdc⟩
  have htd : Reach (addSharedModule G t consumers targetImports) t d :=
    Reach.step (Or.inr (Or.inr ⟨rfl, hd⟩))
  have hct : Reach (addSharedModule G t consumers targetImports) c t :=
    Reach.step (Or.inr (Or.inl ⟨hc, rfl⟩))
  cases hdc with
  | inl hEq =>
    subst hEq
    exact hAcyc t (Reach.trans htd hct)
  | inr hR =>
    have hR' : Reach (addSharedModule G t consumers targetImports) d c :=
      Reach.of_sub (fun _ _ e => Or.inl e) hR
    exact hAcyc t (Reach.trans htd (Reach.trans hR' hct))

/-! ## Section 2: Theorem 2 — Delegation Call-Graph Acyclicity Preservation -/

/-- Replace all outgoing call edges of `dup` with a single delegating call `dup → canon`,
    leaving all outgoing edges of every other vertex `u ≠ dup` unchanged. -/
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

/-- **Theorem 2 (Delegation Call-Graph Acyclicity Preservation)**:
    Replacing `dup`'s outgoing calls with a delegation to `canon` preserves call-graph
    acyclicity whenever `G` is acyclic, `dup ≠ canon`, and `canon` cannot reach `dup`. -/
theorem delegation_preserves_acyclic {V : Type} (G : Graph V) (dup canon : V)
    (hAcyclic : Acyclic G)
    (hNe : dup ≠ canon)
    (hNoBack : ¬ Reach G canon dup) :
    Acyclic (replaceWithDelegation G dup canon) := by
  intro u huu
  rcases reach_delegation_cases huu with hG | ⟨huDup, huCanon⟩
  · exact hAcyclic u hG
  · cases huDup with
    | inl hEq1 =>
      subst hEq1
      cases huCanon with
      | inl hEq2 => exact hNe hEq2
      | inr hR => exact hNoBack hR
    | inr hR1 =>
      cases huCanon with
      | inl hEq2 => subst hEq2; exact hNoBack hR1
      | inr hR2 => exact hNoBack (Reach.trans hR2 hR1)

private theorem reach_avoiding_or_hitting_dup {V : Type} [DecidableEq V] {G : Graph V} {dup : V} :
    ∀ {u w : V}, Reach G u w → u ≠ dup →
      Reach (fun x y => x ≠ dup ∧ G x y) u w ∨ Reach (fun x y => x ≠ dup ∧ G x y) u dup := by
  intro u w h
  induction h with
  | step e =>
    intro hNe
    exact Or.inl (Reach.step ⟨hNe, e⟩)
  | @trans _ v _ _ _ ih1 ih2 =>
    intro hNe
    cases ih1 hNe with
    | inr hHit => exact Or.inr hHit
    | inl hUV =>
      if hv : v = dup then
        subst hv
        exact Or.inr hUV
      else
        cases ih2 hv with
        | inl hVW => exact Or.inl (Reach.trans hUV hVW)
        | inr hVDup => exact Or.inr (Reach.trans hUV hVDup)

/-- **Theorem 2 (Converse — Self or Back-Reach Implies Delegation Cycle)**:
    If `dup = canon` or `canon` can already reach `dup` in `G`, then delegating
    `dup → canon` creates a cycle in `replaceWithDelegation G dup canon`. -/
theorem delegation_cycle_if_back_reach {V : Type} [DecidableEq V] (G : Graph V) (dup canon : V)
    (hBad : dup = canon ∨ Reach G canon dup) :
    ¬ Acyclic (replaceWithDelegation G dup canon) := by
  intro hAcyc
  cases hBad with
  | inl hEq =>
    subst hEq
    exact hAcyc dup (Reach.step (Or.inr ⟨rfl, rfl⟩))
  | inr hReach =>
    if hEq : canon = dup then
      subst hEq
      exact hAcyc canon (Reach.step (Or.inr ⟨rfl, rfl⟩))
    else
      have hAvoid : Reach (fun x y => x ≠ dup ∧ G x y) canon dup := by
        cases reach_avoiding_or_hitting_dup hReach hEq with
        | inl h => exact h
        | inr h => exact h
      have hCD : Reach (replaceWithDelegation G dup canon) canon dup :=
        Reach.of_sub (fun _ _ e => Or.inl e) hAvoid
      have hDC : Reach (replaceWithDelegation G dup canon) dup canon :=
        Reach.step (Or.inr ⟨rfl, rfl⟩)
      exact hAcyc dup (Reach.trans hDC hCD)

/-! ## Section 3: Theorem 3 — Termination / No Infinite Wrapper-Stacking -/

/-- Abstract state of a single code unit (function/definition) in a repository. -/
structure UnitState where
  groupId : Nat
  inTarget : Bool
  isTerminalWrapper : Bool
  bodyTokens : Nat
  delegateCost : Nat
  deriving DecidableEq, Repr

/-- Repository state represented as a finite list of code units. -/
abbrev RepoState := List UnitState

/-- Per-unit Lyapunov potential: terminal wrappers and target-resident canonical helpers
    contribute `0`; every non-terminal unit outside `target` contributes
    `1 + (bodyTokens - delegateCost) ≥ 1`. -/
def unitPotential (u : UnitState) : Nat :=
  if u.isTerminalWrapper || u.inTarget then 0
  else 1 + (u.bodyTokens - u.delegateCost)

/-- Total Lyapunov potential over all units in a repository state. -/
def potential : RepoState → Nat
  | [] => 0
  | u :: rest => unitPotential u + potential rest

theorem potential_append (a b : RepoState) :
    potential (a ++ b) = potential a + potential b := by
  induction a with
  | nil => simp [potential]
  | cons u rest ih =>
    simp [potential, ih]
    omega

theorem potential_zero_of_all_inTarget (xs : RepoState)
    (hAll : ∀ u, u ∈ xs → u.inTarget = true) : potential xs = 0 := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    have hu : u.inTarget = true := hAll u (List.mem_cons_self ..)
    have hRest : potential rest = 0 := ih (fun x hx => hAll x (List.mem_cons_of_mem u hx))
    simp [potential, unitPotential, hu, hRest]

/-- Pointwise non-increasing update across existing repository units. -/
inductive UnitsNonIncreasing : RepoState → RepoState → Prop where
  | nil : UnitsNonIncreasing [] []
  | cons {u u' : UnitState} {rest rest' : RepoState} :
      unitPotential u' ≤ unitPotential u →
      UnitsNonIncreasing rest rest' →
      UnitsNonIncreasing (u :: rest) (u' :: rest')

/-- Pointwise update that never increases any unit's potential and converts at least one
    non-terminal non-target unit into a terminal wrapper. -/
inductive UnitsProgress : RepoState → RepoState → Prop where
  | wrap {u u' : UnitState} {rest rest' : RepoState} :
      u.inTarget = false →
      u.isTerminalWrapper = false →
      u'.isTerminalWrapper = true →
      UnitsNonIncreasing rest rest' →
      UnitsProgress (u :: rest) (u' :: rest')
  | skip {u u' : UnitState} {rest rest' : RepoState} :
      unitPotential u' ≤ unitPotential u →
      UnitsProgress rest rest' →
      UnitsProgress (u :: rest) (u' :: rest')

/-- A single valid Vein extraction step: updates existing units with progress (converting
    at least one non-terminal non-target unit into a terminal wrapper without increasing
    any other unit's potential) and optionally appends newly hoisted canonical helpers
    strictly inside `target`. -/
def ExtractionStep (s s' : RepoState) : Prop :=
  ∃ updated added,
    s' = updated ++ added ∧
    UnitsProgress s updated ∧
    (∀ u, u ∈ added → u.inTarget = true)

theorem potential_le_of_nonIncreasing {s s' : RepoState}
    (h : UnitsNonIncreasing s s') : potential s' ≤ potential s := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hle _ ih =>
    simp only [potential]
    omega

theorem potential_lt_of_progress {s s' : RepoState}
    (h : UnitsProgress s s') : potential s' < potential s := by
  induction h with
  | wrap hTarget hNonTerm hTerm hRest =>
    have hRestLe := potential_le_of_nonIncreasing hRest
    simp only [potential, unitPotential, hTarget, hNonTerm, hTerm, Bool.or_false,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    omega
  | skip hle _ ih =>
    simp only [potential]
    omega

/-- **Theorem 3a (Strict Potential Decrease)**:
    Every valid extraction step strictly decreases the repository Lyapunov potential. -/
theorem extraction_step_decreases_potential {s s' : RepoState}
    (h : ExtractionStep s s') : potential s' < potential s := by
  rcases h with ⟨updated, added, rfl, hProg, hAdded⟩
  rw [potential_append, potential_zero_of_all_inTarget added hAdded, Nat.add_zero]
  exact potential_lt_of_progress hProg

/-- **Theorem 3b (Well-Founded Termination)**:
    The reverse extraction step relation is well-founded, guaranteeing that every
    sequence of valid extraction steps terminates. -/
theorem extraction_terminates : WellFounded (fun s' s => ExtractionStep s s') :=
  Subrelation.wf (fun h => extraction_step_decreases_potential h)
    (InvImage.wf potential Nat.lt_wfRel.wf)

/-- Multi-step extraction trace recording the exact number of extraction steps taken. -/
inductive ExtractionTrace : Nat → RepoState → RepoState → Prop where
  | refl (s : RepoState) : ExtractionTrace 0 s s
  | step {n : Nat} {s₁ s₂ s₃ : RepoState} :
      ExtractionStep s₁ s₂ →
      ExtractionTrace n s₂ s₃ →
      ExtractionTrace (n + 1) s₁ s₃

/-- **Theorem 3c (Explicit Step Bound)**:
    Any `n`-step extraction sequence starting from `s₀` satisfies
    `n + potential sₙ ≤ potential s₀`, and therefore takes at most `potential s₀` steps. -/
theorem extraction_bounded_steps {n : Nat} {s₀ sₙ : RepoState}
    (h : ExtractionTrace n s₀ sₙ) :
    n + potential sₙ ≤ potential s₀ := by
  induction h with
  | refl s => omega
  | step hStep _ ih =>
    have hDec := extraction_step_decreases_potential hStep
    omega

theorem extraction_max_steps {n : Nat} {s₀ sₙ : RepoState}
    (h : ExtractionTrace n s₀ sₙ) :
    n ≤ potential s₀ := by
  have hB := extraction_bounded_steps h
  omega

private theorem trace_of_chain (seq : Nat → RepoState)
    (hChain : ∀ i, ExtractionStep (seq i) (seq (i + 1))) :
    ∀ n, ExtractionTrace n (seq 0) (seq n) := by
  intro n
  induction n with
  | zero => exact ExtractionTrace.refl (seq 0)
  | succ k ih =>
    -- Build trace by extending from the right via a helper
    suffices ∀ m j, ExtractionTrace m (seq j) (seq (j + m)) by
      simpa using this (k + 1) 0
    intro m
    induction m with
    | zero => intro j; simpa using ExtractionTrace.refl (seq j)
    | succ m' ihm =>
      intro j
      have h1 : ExtractionStep (seq j) (seq (j + 1)) := hChain j
      have h2 : ExtractionTrace m' (seq (j + 1)) (seq (j + 1 + m')) := ihm (j + 1)
      have hEq : j + 1 + m' = j + (m' + 1) := by omega
      rw [hEq] at h2
      exact ExtractionTrace.step h1 h2

/-- **Theorem 3d (No Infinite Wrapper-Stacking Loop)**:
    No infinite sequence of valid extraction steps can exist. -/
theorem no_infinite_extraction_chain (seq : Nat → RepoState) :
    ¬ (∀ i, ExtractionStep (seq i) (seq (i + 1))) := by
  intro hChain
  have hTrace := trace_of_chain seq hChain (potential (seq 0) + 1)
  have hBound := extraction_max_steps hTrace
  omega

/-! ## Section 4: Theorem 4 — Strict 2-Pass Idempotency / Fixpoint -/

/-- A planned extraction action targeting a single duplicate clone group. -/
structure ExtractAction where
  groupId : Nat
  deriving DecidableEq, Repr

/-- Whether a unit is an active extraction candidate (non-terminal and outside `target`). -/
def isCandidate (u : UnitState) : Bool :=
  !u.isTerminalWrapper && !u.inTarget

/-- Whether a unit is an active extraction candidate belonging to group `g`. -/
def isCandidateInGroup (g : Nat) (u : UnitState) : Bool :=
  isCandidate u && u.groupId == g

/-- Number of active non-terminal units outside `target` in group `g`. -/
def groupCandidateCount (s : RepoState) (g : Nat) : Nat :=
  (s.filter (isCandidateInGroup g)).length

/-- Deduplicated list of group IDs present in `s`. -/
def distinctGroups : RepoState → List Nat
  | [] => []
  | u :: rest =>
      let gs := distinctGroups rest
      if gs.contains u.groupId then gs else u.groupId :: gs

/-- Planner: schedules every distinct group containing at least 2 active non-terminal
    units outside `target`. -/
def plan (s : RepoState) : List ExtractAction :=
  (distinctGroups s).filterMap fun g =>
    if groupCandidateCount s g ≥ 2 then some { groupId := g } else none

/-- Whether group `g` is scheduled by `actions`. -/
def isScheduled (actions : List ExtractAction) (g : Nat) : Bool :=
  actions.any (fun a => a.groupId == g)

/-- Rewrite a unit under scheduled `actions`: active candidates in scheduled groups become
    terminal delegating wrappers; all other units remain unchanged. -/
def rewriteUnit (actions : List ExtractAction) (u : UnitState) : UnitState :=
  if isCandidate u && isScheduled actions u.groupId then
    { u with isTerminalWrapper := true }
  else
    u

/-- Canonical helper placed strictly inside `target` for a scheduled group action. -/
def makeTargetHelper (a : ExtractAction) : UnitState :=
  { groupId := a.groupId
    inTarget := true
    isTerminalWrapper := false
    bodyTokens := 0
    delegateCost := 0 }

/-- Applier: rewrites all scheduled active candidates into terminal wrappers and places
    canonical helpers only inside `target`. -/
def applyActions (s : RepoState) (actions : List ExtractAction) : RepoState :=
  s.map (rewriteUnit actions) ++ actions.map makeTargetHelper

/-- One full extraction pass: compute `plan s` and apply all planned actions. -/
def applyPass (s : RepoState) : RepoState :=
  applyActions s (plan s)

private theorem mem_distinctGroups_of_mem {s : RepoState} {u : UnitState}
    (hu : u ∈ s) : u.groupId ∈ distinctGroups s := by
  induction s with
  | nil => cases hu
  | cons x rest ih =>
    simp only [distinctGroups]
    cases hu with
    | head =>
      split
      · rename_i hContains
        exact List.contains_iff_mem.mp hContains
      · exact List.mem_cons_self ..
    | tail _ hMem =>
      have hIn := ih hMem
      split
      · exact hIn
      · exact List.mem_cons_of_mem x.groupId hIn

private theorem exists_mem_of_filter_length_pos {α : Type} {p : α → Bool} {xs : List α}
    (hPos : (xs.filter p).length > 0) : ∃ x, x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp at hPos
  | cons x rest ih =>
    cases hpx : p x with
    | true => exact ⟨x, List.mem_cons_self .., hpx⟩
    | false =>
      simp only [List.filter, hpx] at hPos
      rcases ih hPos with ⟨y, hy, hpy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

private theorem isScheduled_plan_of_ge_two {s : RepoState} {g : Nat}
    (hGe : groupCandidateCount s g ≥ 2) :
    isScheduled (plan s) g = true := by
  have hPos : (s.filter (isCandidateInGroup g)).length > 0 := by
    unfold groupCandidateCount at hGe
    omega
  rcases exists_mem_of_filter_length_pos hPos with ⟨u, huMem, huCand⟩
  have hGroupEq : u.groupId = g := by
    simp only [isCandidateInGroup, Bool.and_eq_true, beq_iff_eq] at huCand
    exact huCand.2
  have hgMem : g ∈ distinctGroups s := by
    rw [← hGroupEq]
    exact mem_distinctGroups_of_mem huMem
  have hActMem : ({ groupId := g } : ExtractAction) ∈ plan s := by
    unfold plan
    rw [List.mem_filterMap]
    exact ⟨g, hgMem, by simp [hGe]⟩
  unfold isScheduled
  rw [List.any_eq_true]
  exact ⟨{ groupId := g }, hActMem, by simp⟩

private theorem rewriteUnit_not_cand_when_scheduled {actions : List ExtractAction} {g : Nat}
    (hSched : isScheduled actions g = true) (u : UnitState) :
    isCandidateInGroup g (rewriteUnit actions u) = false := by
  unfold rewriteUnit
  split
  · simp [isCandidateInGroup, isCandidate]
  · rename_i hCond
    cases hC : isCandidate u with
    | false => simp [isCandidateInGroup, hC]
    | true =>
      cases hEq : (u.groupId == g) with
      | false => simp [isCandidateInGroup, hEq]
      | true =>
        have hEq' : u.groupId = g := beq_iff_eq.mp hEq
        exfalso
        apply hCond
        simp [hC, hEq', hSched]

private theorem rewriteUnit_cand_implies_orig {actions : List ExtractAction} {g : Nat}
    (u : UnitState) (h : isCandidateInGroup g (rewriteUnit actions u) = true) :
    isCandidateInGroup g u = true := by
  unfold rewriteUnit at h
  split at h
  · simp [isCandidateInGroup, isCandidate] at h
  · exact h

private theorem filter_map_length_le {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (hImp : ∀ x, p (f x) = true → q x = true) (xs : List α) :
    ((xs.map f).filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map, List.filter]
    cases hpf : p (f x) with
    | true =>
      have hqx : q x = true := hImp x hpf
      simp [hqx]
      omega
    | false =>
      cases hqx : q x <;> simp <;> omega

private theorem filter_eq_nil_of_all_false {α : Type} (p : α → Bool) (xs : List α)
    (hAll : ∀ x, x ∈ xs → p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : p x = false := hAll x (List.mem_cons_self ..)
    simp [List.filter, hx, ih (fun y hy => hAll y (List.mem_cons_of_mem x hy))]

private theorem groupCandidateCount_applyPass_lt_two (s : RepoState) (g : Nat) :
    groupCandidateCount (applyPass s) g < 2 := by
  unfold groupCandidateCount applyPass applyActions
  rw [List.filter_append, List.length_append]
  have hHelpersNil : ((plan s).map makeTargetHelper).filter (isCandidateInGroup g) = [] := by
    apply filter_eq_nil_of_all_false
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    simp [isCandidateInGroup, isCandidate, makeTargetHelper]
  rw [hHelpersNil, List.length_nil, Nat.add_zero]
  by_cases hGe : groupCandidateCount s g ≥ 2
  · have hSched := isScheduled_plan_of_ge_two hGe
    have hMappedNil : (s.map (rewriteUnit (plan s))).filter (isCandidateInGroup g) = [] := by
      apply filter_eq_nil_of_all_false
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨u, _, rfl⟩
      exact rewriteUnit_not_cand_when_scheduled hSched u
    rw [hMappedNil]
    simp
  · have hLe := filter_map_length_le (rewriteUnit (plan s)) (isCandidateInGroup g)
      (isCandidateInGroup g) (fun u hu => rewriteUnit_cand_implies_orig u hu) s
    unfold groupCandidateCount at hGe
    omega

/-- **Theorem 4 (Strict 2-Pass Idempotency / Fixpoint)**:
    After Pass 1 (`applyPass s`) extracts every group with `≥ 2` active candidates into
    `target` and rewrites those candidates into terminal wrappers, Pass 2 sees `< 2`
    active candidates in every group and therefore plans `[]`. -/
theorem two_pass_fixpoint (s : RepoState) : plan (applyPass s) = [] := by
  unfold plan
  suffices ∀ gs : List Nat,
      (gs.filterMap fun g =>
        if groupCandidateCount (applyPass s) g ≥ 2 then some ({ groupId := g } : ExtractAction) else none) = [] by
    exact this (distinctGroups (applyPass s))
  intro gs
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hLt : groupCandidateCount (applyPass s) g < 2 :=
      groupCandidateCount_applyPass_lt_two s g
    have hNotGe : ¬ (groupCandidateCount (applyPass s) g ≥ 2) := by omega
    simp [List.filterMap, hNotGe, ih]

private theorem unitPotential_rewriteUnit_le (actions : List ExtractAction) (u : UnitState) :
    unitPotential (rewriteUnit actions u) ≤ unitPotential u := by
  unfold rewriteUnit
  split
  · simp [unitPotential]
  · exact Nat.le_refl _

private theorem unitsNonIncreasing_map_rewrite (actions : List ExtractAction) (s : RepoState) :
    UnitsNonIncreasing s (s.map (rewriteUnit actions)) := by
  induction s with
  | nil => exact UnitsNonIncreasing.nil
  | cons u rest ih =>
    exact UnitsNonIncreasing.cons (unitPotential_rewriteUnit_le actions u) ih

private theorem unitsProgress_map_rewrite {actions : List ExtractAction} {s : RepoState}
    (hExists : ∃ u, u ∈ s ∧ isCandidate u = true ∧ isScheduled actions u.groupId = true) :
    UnitsProgress s (s.map (rewriteUnit actions)) := by
  induction s with
  | nil =>
    rcases hExists with ⟨_, hMem, _⟩
    cases hMem
  | cons u rest ih =>
    rcases hExists with ⟨w, hwMem, hwCand, hwSched⟩
    cases hwMem with
    | head =>
      have hTarget : u.inTarget = false := by
        simp [isCandidate] at hwCand
        exact hwCand.2
      have hNonTerm : u.isTerminalWrapper = false := by
        simp [isCandidate] at hwCand
        exact hwCand.1
      have hTerm : (rewriteUnit actions u).isTerminalWrapper = true := by
        simp [rewriteUnit, hwCand, hwSched]
      exact UnitsProgress.wrap hTarget hNonTerm hTerm (unitsNonIncreasing_map_rewrite actions rest)
    | tail _ hInRest =>
      exact UnitsProgress.skip (unitPotential_rewriteUnit_le actions u)
        (ih ⟨w, hInRest, hwCand, hwSched⟩)

/-- **Bridge between Theorems 3 & 4**:
    Whenever `plan s ≠ []`, `applyPass s` is a valid `ExtractionStep` and therefore
    strictly decreases `potential`. -/
theorem apply_pass_is_extraction_step {s : RepoState} (hNonEmpty : plan s ≠ []) :
    ExtractionStep s (applyPass s) := by
  cases hPlan : plan s with
  | nil => exact False.elim (hNonEmpty hPlan)
  | cons a rest =>
    have hMem : a ∈ plan s := by rw [hPlan]; exact List.mem_cons_self ..
    have hGe : groupCandidateCount s a.groupId ≥ 2 := by
      unfold plan at hMem
      rw [List.mem_filterMap] at hMem
      rcases hMem with ⟨g, _, hIf⟩
      split at hIf
      · rename_i hG
        injection hIf with hEq
        cases hEq
        exact hG
      · cases hIf
    have hPos : (s.filter (isCandidateInGroup a.groupId)).length > 0 := by
      unfold groupCandidateCount at hGe
      omega
    rcases exists_mem_of_filter_length_pos hPos with ⟨u, huMem, huCandInG⟩
    simp only [isCandidateInGroup, Bool.and_eq_true, beq_iff_eq] at huCandInG
    have hSched : isScheduled (plan s) u.groupId = true := by
      rw [huCandInG.2]
      exact isScheduled_plan_of_ge_two hGe
    refine ⟨s.map (rewriteUnit (plan s)), (plan s).map makeTargetHelper, rfl,
      unitsProgress_map_rewrite ⟨u, huMem, huCandInG.1, hSched⟩, ?_⟩
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨act, _, rfl⟩
    rfl

theorem apply_pass_decreases_potential {s : RepoState} (hNonEmpty : plan s ≠ []) :
    potential (applyPass s) < potential s :=
  extraction_step_decreases_potential (apply_pass_is_extraction_step hNonEmpty)

/-! ## Section 5: Theorem 5 — Soundness of Executable Decidable Cycle Guard -/

/-- Directed graph induced by a finite edge list over `Nat` vertices. -/
def EdgeGraph (edges : List (Nat × Nat)) : Graph Nat :=
  fun u v => (u, v) ∈ edges

/-- Every edge endpoint in `edges` is strictly below `bound`. -/
def NodesBounded (edges : List (Nat × Nat)) (bound : Nat) : Prop :=
  ∀ u v, (u, v) ∈ edges → u < bound ∧ v < bound

/-- One BFS frontier expansion step: keeps existing frontier vertices and appends all
    direct out-neighbors along `edges`. -/
def expandFrontier (edges : List (Nat × Nat)) (frontier : List Nat) : List Nat :=
  frontier ++ edges.filterMap (fun e => if frontier.contains e.1 then some e.2 else none)

/-- Iterated BFS frontier expansion for `fuel` hops. -/
def bfsFrontier (edges : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, frontier => frontier
  | fuel + 1, frontier => bfsFrontier edges fuel (expandFrontier edges frontier)

/-- Executable decidable reachability checker: returns `true` iff `dst` is reachable
    from `src` in at least 1 and at most `fuel` edges along `edges`. -/
def canReach (edges : List (Nat × Nat)) (fuel : Nat) (src dst : Nat) : Bool :=
  let firstStep := edges.filterMap (fun e => if e.1 == src then some e.2 else none)
  match fuel with
  | 0 => false
  | k + 1 => (bfsFrontier edges k firstStep).contains dst

/-- Executable decidable cycle guard mirroring `vein-core`'s cycle detector:
    adding edge `fromNode → toNode` creates a cycle iff `fromNode == toNode` or
    `toNode` can already reach `fromNode` within `bound` steps. -/
def wouldCreateCycle (edges : List (Nat × Nat)) (bound : Nat) (fromNode toNode : Nat) : Bool :=
  (fromNode == toNode) || canReach edges bound toNode fromNode

/-- An explicit non-empty walk from `u` to `w` with intermediate vertex list `vs`
    (containing `vs.length + 1` edges). -/
inductive Walk {V : Type} (G : Graph V) : V → V → List V → Prop where
  | single {u v : V} : G u v → Walk G u v []
  | cons {u v w : V} {vs : List V} : G u v → Walk G v w vs → Walk G u w (v :: vs)

private theorem Walk.append {V : Type} {G : Graph V} {u v w : V} {vs₁ vs₂ : List V}
    (w1 : Walk G u v vs₁) (w2 : Walk G v w vs₂) : Walk G u w (vs₁ ++ v :: vs₂) := by
  induction w1 with
  | single h => exact Walk.cons h w2
  | cons h _ ih => exact Walk.cons h (ih w2)

private theorem reach_to_walk {V : Type} {G : Graph V} {u v : V}
    (h : Reach G u v) : ∃ vs, Walk G u v vs := by
  induction h with
  | step e => exact ⟨[], Walk.single e⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨vs1, w1⟩
    rcases ih2 with ⟨vs2, w2⟩
    exact ⟨vs1 ++ _ :: vs2, w1.append w2⟩

private theorem walk_to_reach {V : Type} {G : Graph V} {u v : V} {vs : List V}
    (w : Walk G u v vs) : Reach G u v := by
  induction w with
  | single h => exact Reach.step h
  | cons h _ ih => exact Reach.trans (Reach.step h) ih

private theorem walk_split {V : Type} {G : Graph V} {u w x : V} {a b : List V}
    (hw : Walk G u w (a ++ x :: b)) :
    Walk G u x a ∧ Walk G x w b := by
  induction a generalizing u with
  | nil =>
    cases hw with
    | cons h1 h2 => exact ⟨Walk.single h1, h2⟩
  | cons y rest ih =>
    cases hw with
    | cons h1 h2 =>
      have ⟨hl, hr⟩ := ih h2
      exact ⟨Walk.cons h1 hl, hr⟩

private theorem walk_splice {V : Type} {G : Graph V} {u w x : V} {a b c : List V}
    (hw : Walk G u w (a ++ x :: (b ++ x :: c))) :
    Walk G u w (a ++ x :: c) := by
  have ⟨hl, hbc⟩ := walk_split hw
  have ⟨_, hr⟩ := walk_split hbc
  exact hl.append hr

private theorem walk_endpoints_bounded {edges : List (Nat × Nat)} {bound u w : Nat} {vs : List Nat}
    (hBound : NodesBounded edges bound) (hw : Walk (EdgeGraph edges) u w vs) :
    ∀ x, x ∈ u :: vs → x < bound := by
  induction hw with
  | single h =>
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact (hBound _ _ h).1
  | cons h _ ih =>
    intro x hx
    cases hx with
    | head => exact (hBound _ _ h).1
    | tail _ hIn => exact ih x hIn

/-- Constructive decomposition of a `List Nat` into either `Nodup` or an explicit
    duplicate witness `a ++ x :: b ++ x :: c`. -/
private theorem list_nodup_or_dup (l : List Nat) :
    l.Nodup ∨ ∃ a x b c, l = a ++ x :: (b ++ x :: c) := by
  induction l with
  | nil => exact Or.inl List.nodup_nil
  | cons y rest ih =>
    cases ih with
    | inr hDup =>
      rcases hDup with ⟨a, x, b, c, hEq⟩
      exact Or.inr ⟨y :: a, x, b, c, by simp [hEq]⟩
    | inl hNodup =>
      by_cases hy : y ∈ rest
      · rcases List.append_of_mem hy with ⟨b, c, hRest⟩
        exact Or.inr ⟨[], y, b, c, by simp [hRest]⟩
      · exact Or.inl (List.nodup_cons.mpr ⟨hy, hNodup⟩)

/-- Every walk can be shortened to a simple walk whose visited prefix `u :: vs'` has
    no duplicate vertices. -/
private theorem walk_to_simple {edges : List (Nat × Nat)} {u w : Nat} :
    ∀ (n : Nat) (vs : List Nat), vs.length ≤ n → Walk (EdgeGraph edges) u w vs →
      ∃ vs', Walk (EdgeGraph edges) u w vs' ∧ (u :: vs').Nodup := by
  intro n
  induction n with
  | zero =>
    intro vs hLen hw
    have hNil : vs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLen)
    subst hNil
    exact ⟨[], hw, by simp⟩
  | succ k ih =>
    intro vs hLen hw
    by_cases hu : u ∈ vs
    · rcases List.append_of_mem hu with ⟨a, b, hEq⟩
      subst hEq
      have ⟨_, hSuffix⟩ := walk_split hw
      have hBLen : b.length ≤ k := by simp at hLen; omega
      exact ih b hBLen hSuffix
    · cases list_nodup_or_dup vs with
      | inl hNodup =>
        exact ⟨vs, hw, List.nodup_cons.mpr ⟨hu, hNodup⟩⟩
      | inr hDup =>
        rcases hDup with ⟨a, x, b, c, hEq⟩
        subst hEq
        have hSpliced := walk_splice hw
        have hSLen : (a ++ x :: c).length ≤ k := by simp at hLen ⊢; omega
        exact ih (a ++ x :: c) hSLen hSpliced

private theorem nodup_remove_middle {α : Type} {a b : List α} {x : α}
    (h : (a ++ x :: b).Nodup) : (a ++ b).Nodup ∧ x ∉ a ++ b := by
  have hPerm := List.perm_middle (l₁ := a) (l₂ := b) (a := x)
  have hCons : (x :: (a ++ b)).Nodup := hPerm.nodup_iff.mp h
  rw [List.nodup_cons] at hCons
  exact ⟨hCons.2, hCons.1⟩

/-- Pigeonhole principle for duplicate-free lists of natural numbers strictly below `bound`. -/
private theorem nodup_bounded_length_le :
    ∀ (bound : Nat) (l : List Nat), l.Nodup → (∀ x, x ∈ l → x < bound) → l.length ≤ bound := by
  intro bound
  induction bound with
  | zero =>
    intro l _ hLt
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have := hLt x (List.mem_cons_self ..)
      omega
  | succ b ih =>
    intro l hNodup hLt
    by_cases hb : b ∈ l
    · rcases List.append_of_mem hb with ⟨a, c, hEq⟩
      subst hEq
      have ⟨hNodupAC, hbNotIn⟩ := nodup_remove_middle hNodup
      have hLtB : ∀ x, x ∈ a ++ c → x < b := by
        intro x hx
        have hxIn : x ∈ a ++ b :: c := by
          rw [List.mem_append] at hx ⊢
          cases hx with
          | inl ha => exact Or.inl ha
          | inr hc => exact Or.inr (List.mem_cons_of_mem b hc)
        have hLtSucc : x < b + 1 := hLt x hxIn
        have hNe : x ≠ b := fun hEq => hbNotIn (hEq ▸ hx)
        omega
      have hLenAC := ih (a ++ c) hNodupAC hLtB
      simp at hLenAC ⊢
      omega
    · have hLtB : ∀ x, x ∈ l → x < b := by
        intro x hx
        have hLtSucc : x < b + 1 := hLt x hx
        have hNe : x ≠ b := fun hEq => hb (hEq ▸ hx)
        omega
      have hLen := ih l hNodup hLtB
      omega

private theorem mem_expandFrontier_left {edges : List (Nat × Nat)} {frontier : List Nat} {x : Nat}
    (hx : x ∈ frontier) : x ∈ expandFrontier edges frontier := by
  unfold expandFrontier
  exact List.mem_append_left _ hx

private theorem mem_expandFrontier_step {edges : List (Nat × Nat)} {frontier : List Nat} {x y : Nat}
    (hx : x ∈ frontier) (he : (x, y) ∈ edges) : y ∈ expandFrontier edges frontier := by
  unfold expandFrontier
  apply List.mem_append_right
  rw [List.mem_filterMap]
  refine ⟨(x, y), he, ?_⟩
  simp [hx]

private theorem mem_bfsFrontier_mono {edges : List (Nat × Nat)} :
    ∀ (k : Nat) (frontier : List Nat) {x : Nat},
      x ∈ frontier → x ∈ bfsFrontier edges k frontier := by
  intro k
  induction k with
  | zero => intro _ _ hx; exact hx
  | succ k' ih =>
    intro frontier x hx
    exact ih (expandFrontier edges frontier) (mem_expandFrontier_left hx)

private theorem mem_bfsFrontier_of_walk {edges : List (Nat × Nat)} {x w : Nat} {vs : List Nat}
    (hw : Walk (EdgeGraph edges) x w vs) :
    ∀ (k : Nat) (frontier : List Nat),
      x ∈ frontier → vs.length + 1 ≤ k → w ∈ bfsFrontier edges k frontier := by
  induction hw with
  | single h =>
    intro k frontier hx hLen
    cases k with
    | zero => simp at hLen
    | succ k' =>
      exact mem_bfsFrontier_mono k' (expandFrontier edges frontier)
        (mem_expandFrontier_step hx h)
  | @cons _ _ _ vs' h _ ih =>
    intro k frontier hx hLen
    cases k with
    | zero => simp at hLen
    | succ k' =>
      have hLen' : vs'.length + 1 ≤ k' := by simp at hLen; omega
      exact ih k' (expandFrontier edges frontier) (mem_expandFrontier_step hx h) hLen'

private theorem canReach_true_of_walk {edges : List (Nat × Nat)} {bound src dst : Nat}
    {vs : List Nat} (hw : Walk (EdgeGraph edges) src dst vs)
    (hLen : vs.length + 1 ≤ bound) :
    canReach edges bound src dst = true := by
  cases bound with
  | zero => omega
  | succ k =>
    unfold canReach
    rw [List.contains_iff_mem]
    cases hw with
    | single hEdge =>
      have hMemFirst : dst ∈ edges.filterMap (fun e => if e.1 == src then some e.2 else none) := by
        rw [List.mem_filterMap]
        exact ⟨(src, dst), hEdge, by simp⟩
      exact mem_bfsFrontier_mono k _ hMemFirst
    | @cons _ v _ vs' hEdge hRest =>
      have hMemFirst : v ∈ edges.filterMap (fun e => if e.1 == src then some e.2 else none) := by
        rw [List.mem_filterMap]
        exact ⟨(src, v), hEdge, by simp⟩
      have hLen' : vs'.length + 1 ≤ k := by simp at hLen; omega
      exact mem_bfsFrontier_of_walk hRest k _ hMemFirst hLen'

/-- **Theorem 5a (Soundness of Executable BFS Reachability Guard)**:
    For any finite edge list whose vertices are `< bound`, if `canReach edges bound src dst`
    returns `false`, then `dst` is provably unreachable from `src` in `EdgeGraph edges`. -/
theorem bfs_guard_sound (edges : List (Nat × Nat)) (bound src dst : Nat)
    (hBound : NodesBounded edges bound)
    (hFalse : canReach edges bound src dst = false) :
    ¬ Reach (EdgeGraph edges) src dst := by
  intro hReach
  rcases reach_to_walk hReach with ⟨vs, hw⟩
  rcases walk_to_simple vs.length vs (Nat.le_refl _) hw with ⟨vs', hw', hNodup⟩
  have hBounded : ∀ x, x ∈ src :: vs' → x < bound := walk_endpoints_bounded hBound hw'
  have hLen : (src :: vs').length ≤ bound := nodup_bounded_length_le bound (src :: vs') hNodup hBounded
  simp only [List.length_cons] at hLen
  have hTrue : canReach edges bound src dst = true := canReach_true_of_walk hw' hLen
  rw [hTrue] at hFalse
  cases hFalse

/-- **Theorem 5b (Soundness of Executable Decidable Cycle Guard)**:
    If `wouldCreateCycle edges bound fromNode toNode = false` on a `bound`-bounded graph,
    then `fromNode ≠ toNode` and `toNode` cannot reach `fromNode` in `EdgeGraph edges`. -/
theorem would_create_cycle_sound (edges : List (Nat × Nat)) (bound fromNode toNode : Nat)
    (hBound : NodesBounded edges bound)
    (hFalse : wouldCreateCycle edges bound fromNode toNode = false) :
    fromNode ≠ toNode ∧ ¬ Reach (EdgeGraph edges) toNode fromNode := by
  unfold wouldCreateCycle at hFalse
  rw [Bool.or_eq_false_iff] at hFalse
  have hNe : fromNode ≠ toNode := by
    intro hEq
    subst hEq
    simp at hFalse
  exact ⟨hNe, bfs_guard_sound edges bound toNode fromNode hBound hFalse.2⟩

private theorem expandFrontier_sound {edges : List (Nat × Nat)} {frontier : List Nat}
    {src y : Nat}
    (hInv : ∀ x, x ∈ frontier → Reach (EdgeGraph edges) src x)
    (hy : y ∈ expandFrontier edges frontier) :
    Reach (EdgeGraph edges) src y := by
  unfold expandFrontier at hy
  rw [List.mem_append] at hy
  cases hy with
  | inl hIn => exact hInv y hIn
  | inr hNew =>
    rw [List.mem_filterMap] at hNew
    rcases hNew with ⟨⟨a, b⟩, hEdge, hIf⟩
    split at hIf
    · rename_i hCont
      injection hIf with hEq
      subst hEq
      have ha : a ∈ frontier := List.contains_iff_mem.mp hCont
      exact Reach.trans (hInv a ha) (Reach.step hEdge)
    · cases hIf

private theorem bfsFrontier_sound {edges : List (Nat × Nat)} {src : Nat} :
    ∀ (k : Nat) (frontier : List Nat),
      (∀ x, x ∈ frontier → Reach (EdgeGraph edges) src x) →
      ∀ y, y ∈ bfsFrontier edges k frontier → Reach (EdgeGraph edges) src y := by
  intro k
  induction k with
  | zero => intro _ hInv y hy; exact hInv y hy
  | succ k' ih =>
    intro frontier hInv y hy
    exact ih (expandFrontier edges frontier) (fun z hz => expandFrontier_sound hInv hz) y hy

/-- Completeness / precision direction: whenever `canReach` returns `true`, a genuine
    graph path exists in `EdgeGraph edges` (zero false positives). -/
theorem can_reach_implies_reach (edges : List (Nat × Nat)) (fuel src dst : Nat)
    (hTrue : canReach edges fuel src dst = true) :
    Reach (EdgeGraph edges) src dst := by
  cases fuel with
  | zero => simp [canReach] at hTrue
  | succ k =>
    unfold canReach at hTrue
    have hMem := List.contains_iff_mem.mp hTrue
    apply bfsFrontier_sound k _ _ dst hMem
    intro x hx
    rw [List.mem_filterMap] at hx
    rcases hx with ⟨⟨a, b⟩, hEdge, hIf⟩
    split at hIf
    · rename_i hEqA
      injection hIf with hEqB
      have hA : a = src := beq_iff_eq.mp hEqA
      subst hA
      subst hEqB
      exact Reach.step hEdge
    · cases hIf

/-- Exact equivalence between the executable BFS reachability checker and propositional
    graph reachability on any `bound`-bounded finite graph. -/
theorem can_reach_iff_reach (edges : List (Nat × Nat)) (bound src dst : Nat)
    (hBound : NodesBounded edges bound) :
    canReach edges bound src dst = true ↔ Reach (EdgeGraph edges) src dst := by
  constructor
  · exact can_reach_implies_reach edges bound src dst
  · intro hReach
    cases hBool : canReach edges bound src dst with
    | true => rfl
    | false => exact False.elim (bfs_guard_sound edges bound src dst hBound hBool hReach)

/-- **End-to-End Composition (Theorem 2 + Theorem 5)**:
    If an acyclic `bound`-bounded call graph passes the executable cycle guard
    `wouldCreateCycle edges bound dup canon = false`, then delegating `dup → canon`
    provably preserves call-graph acyclicity. -/
theorem delegation_with_bfs_guard_preserves_acyclic
    (edges : List (Nat × Nat)) (bound dup canon : Nat)
    (hAcyclic : Acyclic (EdgeGraph edges))
    (hBound : NodesBounded edges bound)
    (hGuard : wouldCreateCycle edges bound dup canon = false) :
    Acyclic (replaceWithDelegation (EdgeGraph edges) dup canon) := by
  have ⟨hNe, hNoBack⟩ := would_create_cycle_sound edges bound dup canon hBound hGuard
  exact delegation_preserves_acyclic (EdgeGraph edges) dup canon hAcyclic hNe hNoBack

end VeinAcyclicity
