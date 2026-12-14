/-!
# Machine-Verified Formal Proof of Vein's Keyed-Graph Vertex Interning Bijection

Standalone Lean 4.36.0 development (zero `sorry`, zero `admit`, zero custom `axiom`,
zero external Mathlib dependencies) closing the formal bridge between:

1. `crates/vein-core/src/extract/acyclicity.rs`'s keyed-graph adapters
   (`intern_adj`, `adj_can_reach`, `adj_would_create_cycle`, `adj_delegation_is_acyclic`,
   `adj_import_dag_addition_is_acyclic`) over arbitrary finite `Ord`/`DecidableEq` keys
   (`K = String`, `UnitId`, module paths, crate names), and
2. `proofs/VeinAcyclicity.lean`'s integer-graph acyclicity and executable BFS soundness
   theorems over `0..verts.length`.

## Verified Theorems (`namespace VeinInterning`)

- `intern_injective`: vertex interning `intern verts : K → Option Nat` is injective.
- `intern_bounded`: every interned index is strictly below `verts.length`.
- `intern_getElem` & `intern_getElem_of_nodup`: when `verts.Nodup`, `intern verts` is
  a true bijection between `{k // k ∈ verts}` and `{i : Nat // i < verts.length}`.
- `intern_edges_iff`: `(i, j) ∈ internEdges verts adj ↔ ∃ u v, intern verts u = some i ∧ intern verts v = some j ∧ adj u v`.
- `intern_nodes_bounded`: every edge `(i, j) ∈ internEdges verts adj` satisfies
  `NodesBounded (internEdges verts adj) verts.length` (`i < verts.length ∧ j < verts.length`).
- `intern_reach_iff`: `Reach adj u v ↔ Reach (EdgeGraph (internEdges verts adj)) i j`
  for `intern verts u = some i`, `intern verts v = some j` under `GraphContained verts adj`.
- `intern_acyclic_iff`: `Acyclic adj ↔ Acyclic (EdgeGraph (internEdges verts adj))`.
- `adj_can_reach_iff_reach`: executable keyed-graph BFS agrees iff with propositional `Reach adj`.
- `adj_would_create_cycle_sound` & `adj_delegation_preserves_acyclic`: executable keyed-graph
  cycle guard soundness lifted to arbitrary `K`.
- `adj_import_dag_addition_sound`: executable keyed-graph 5-precondition import-DAG guard
  soundness lifted to arbitrary `K`.
-/

namespace VeinInterning

/-! ## Section 0: Core Directed Graph & Reachability Model -/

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

/-- Directed graph induced by a finite edge list over `Nat` vertices. -/
def EdgeGraph (edges : List (Nat × Nat)) : Graph Nat :=
  fun u v => (u, v) ∈ edges

/-- Every edge endpoint in `edges` is strictly below `bound`. -/
def NodesBounded (edges : List (Nat × Nat)) (bound : Nat) : Prop :=
  ∀ u v, (u, v) ∈ edges → u < bound ∧ v < bound

/-- Add edges for a shared module `t`: every consumer `c` imports `t` (`c → t`),
    and `t` imports every dependency `d` in `targetImports` (`t → d`). -/
def addSharedModule {V : Type} (G : Graph V) (t : V)
    (consumers targetImports : V → Prop) : Graph V :=
  fun u v => G u v ∨ (consumers u ∧ v = t) ∨ (u = t ∧ targetImports v)

/-- Replace all outgoing call edges of `dup` with a single delegating call `dup → canon`. -/
def replaceWithDelegation {V : Type} (G : Graph V) (dup canon : V) : Graph V :=
  fun u v => (u ≠ dup ∧ G u v) ∨ (u = dup ∧ v = canon)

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

/-! ## Section 1: Integer-Graph Acyclicity & Executable BFS Soundness -/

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

/-- Import-DAG acyclicity preservation for any vertex type `V`. -/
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

/-- Delegation call-graph acyclicity preservation for any vertex type `V`. -/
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

/-- One BFS frontier expansion step: keeps existing frontier vertices and appends all
    direct out-neighbors along `edges`. -/
def expandFrontier (edges : List (Nat × Nat)) (frontier : List Nat) : List Nat :=
  frontier ++ edges.filterMap (fun e => if frontier.contains e.1 then some e.2 else none)

/-- Iterated BFS frontier expansion for `fuel` hops. -/
def bfsFrontier (edges : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, frontier => frontier
  | fuel + 1, frontier => bfsFrontier edges fuel (expandFrontier edges frontier)

/-- Executable decidable reachability checker mirroring `VeinAcyclicity.canReach`
    and `acyclicity.rs::can_reach`. -/
def canReach (edges : List (Nat × Nat)) (fuel : Nat) (src dst : Nat) : Bool :=
  let firstStep := edges.filterMap (fun e => if e.1 == src then some e.2 else none)
  match fuel with
  | 0 => false
  | k + 1 => (bfsFrontier edges k firstStep).contains dst

/-- Executable decidable cycle guard mirroring `VeinAcyclicity.wouldCreateCycle`
    and `acyclicity.rs::would_create_cycle`. -/
def wouldCreateCycle (edges : List (Nat × Nat)) (bound : Nat) (fromNode toNode : Nat) : Bool :=
  (fromNode == toNode) || canReach edges bound toNode fromNode

/-- Executable decidable 5-precondition import-DAG guard mirroring
    `acyclicity.rs::import_dag_addition_is_acyclic`. -/
def importDagAdditionIsAcyclic (edges : List (Nat × Nat)) (bound target : Nat)
    (consumers targetImports : List Nat) : Bool :=
  consumers.all (fun c => c != target && !canReach edges bound target c) &&
  targetImports.all (fun d =>
    d != target && !canReach edges bound d target &&
    consumers.all (fun c => d != c && !canReach edges bound d c))

private inductive Walk {V : Type} (G : Graph V) : V → V → List V → Prop where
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

theorem can_reach_iff_reach (edges : List (Nat × Nat)) (bound src dst : Nat)
    (hBound : NodesBounded edges bound) :
    canReach edges bound src dst = true ↔ Reach (EdgeGraph edges) src dst := by
  constructor
  · exact can_reach_implies_reach edges bound src dst
  · intro hReach
    cases hBool : canReach edges bound src dst with
    | true => rfl
    | false => exact False.elim (bfs_guard_sound edges bound src dst hBound hBool hReach)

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

/-! ## Section 2: Keyed-Graph Vertex Interning Bijection (`intern`, `internEdges`) -/

/-- Deterministic position-based vertex interning into `0..verts.length`,
    mirroring `acyclicity.rs::intern_adj`'s `BTreeSet::into_iter().enumerate()`. -/
def intern {K : Type} [DecidableEq K] : List K → K → Option Nat
  | [], _ => none
  | x :: xs, k =>
      if k = x then some 0
      else (intern xs k).map (· + 1)

/-- Containment invariant for a vertex table `verts` backing a finite keyed adjacency
    relation `adj`: every edge endpoint `(u, v)` of `adj` appears in `verts`, mirroring
    `acyclicity.rs::intern_adj` inserting every map key and neighbor into `nodes`. -/
def GraphContained {K : Type} (verts : List K) (adj : Graph K) : Prop :=
  ∀ u v, adj u v → u ∈ verts ∧ v ∈ verts

/-- Interned integer edge list for a finite keyed adjacency relation `adj` backed by
    `verts`, mirroring `acyclicity.rs::intern_adj`'s `edges` vector. -/
def internEdges {K : Type} [DecidableEq K] (verts : List K) (adj : Graph K)
    [∀ u v, Decidable (adj u v)] : List (Nat × Nat) :=
  verts.flatMap fun u =>
    verts.filterMap fun v =>
      if adj u v then
        match intern verts u, intern verts v with
        | some i, some j => some (i, j)
        | _, _ => none
      else
        none

/-- **Theorem 1 (`intern_injective`)**:
    Vertex interning assigns distinct indices to distinct keys. -/
theorem intern_injective {K : Type} [DecidableEq K]
    (verts : List K) {u v : K} {i : Nat}
    (hu : intern verts u = some i) (hv : intern verts v = some i) :
    u = v := by
  induction verts generalizing i with
  | nil => simp [intern] at hu
  | cons x xs ih =>
    simp only [intern] at hu hv
    by_cases hux : u = x
    · simp [hux] at hu
      subst hu
      by_cases hvx : v = x
      · exact hux.trans hvx.symm
      · simp [hvx] at hv
    · simp [hux] at hu
      rcases hu with ⟨i', hu', hi'⟩
      by_cases hvx : v = x
      · simp [hvx] at hv
        omega
      · simp [hvx] at hv
        rcases hv with ⟨j', hv', hj'⟩
        have hEqIdx : i' = j' := by omega
        subst hEqIdx
        exact ih hu' hv'

/-- **Theorem 2 (`intern_bounded`)**:
    Every interned vertex index is strictly less than `verts.length`. -/
theorem intern_bounded {K : Type} [DecidableEq K]
    (verts : List K) {u : K} {i : Nat}
    (hu : intern verts u = some i) :
    i < verts.length := by
  induction verts generalizing i with
  | nil => simp [intern] at hu
  | cons x xs ih =>
    simp only [intern] at hu
    by_cases hux : u = x
    · simp [hux] at hu
      subst hu
      simp
    · simp [hux] at hu
      rcases hu with ⟨i', hu', rfl⟩
      have hLt := ih hu'
      simp
      omega

/-- Every key that interns to `some i` is a member of `verts`. -/
theorem intern_mem_of_some {K : Type} [DecidableEq K]
    (verts : List K) {u : K} {i : Nat}
    (hu : intern verts u = some i) :
    u ∈ verts := by
  induction verts generalizing i with
  | nil => simp [intern] at hu
  | cons x xs ih =>
    simp only [intern] at hu
    by_cases hux : u = x
    · subst hux; exact List.mem_cons_self ..
    · simp [hux] at hu
      rcases hu with ⟨i', hu', _⟩
      exact List.mem_cons_of_mem x (ih hu')

/-- Every member of `verts` interns to some index in `0..verts.length`. -/
theorem intern_of_mem {K : Type} [DecidableEq K]
    (verts : List K) {u : K} (hu : u ∈ verts) :
    ∃ i, intern verts u = some i := by
  induction verts with
  | nil => cases hu
  | cons x xs ih =>
    by_cases hux : u = x
    · exact ⟨0, by simp [intern, hux]⟩
    · cases hu with
      | head => exact False.elim (hux rfl)
      | tail _ hIn =>
        rcases ih hIn with ⟨i, hi⟩
        exact ⟨i + 1, by simp [intern, hux, hi]⟩

/-- Left-inverse property: if `intern verts u = some i`, then `verts[i] = u`. -/
theorem intern_getElem {K : Type} [DecidableEq K]
    (verts : List K) {u : K} {i : Nat}
    (hu : intern verts u = some i) :
    ∃ h : i < verts.length, verts[i] = u := by
  induction verts generalizing i with
  | nil => simp [intern] at hu
  | cons x xs ih =>
    simp only [intern] at hu
    by_cases hux : u = x
    · simp [hux] at hu
      subst hu
      exact ⟨by simp, hux.symm⟩
    · simp [hux] at hu
      rcases hu with ⟨i', hu', rfl⟩
      rcases ih hu' with ⟨hLt, hEq⟩
      exact ⟨by simp; omega, by simp [hEq]⟩

/-- Right-inverse property under `verts.Nodup`: every valid index `i < verts.length`
    recovers `intern verts verts[i] = some i`, establishing a true bijection between
    `{k // k ∈ verts}` and `Fin verts.length`. -/
theorem intern_getElem_of_nodup {K : Type} [DecidableEq K]
    (verts : List K) (hNodup : verts.Nodup) :
    ∀ (i : Nat) (h : i < verts.length), intern verts verts[i] = some i := by
  induction verts with
  | nil =>
    intro i h
    simp at h
  | cons x xs ih =>
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hxNotIn, hXsNodup⟩
    intro i h
    cases i with
    | zero =>
      simp [intern]
    | succ i' =>
      have hLt : i' < xs.length := by simp at h; omega
      have hNe : xs[i'] ≠ x := by
        intro hEq
        exact hxNotIn (hEq ▸ List.getElem_mem hLt)
      have hRec := ih hXsNodup i' hLt
      simp [intern, hNe, hRec]

/-- **Theorem 3 (`intern_edges_iff`)**:
    Exact characterization of edges in `internEdges verts adj`. -/
theorem intern_edges_iff {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (i j : Nat) :
    (i, j) ∈ internEdges verts adj ↔
      ∃ u v, intern verts u = some i ∧ intern verts v = some j ∧ adj u v := by
  constructor
  · intro hMem
    unfold internEdges at hMem
    rw [List.mem_flatMap] at hMem
    rcases hMem with ⟨u, _, hInner⟩
    rw [List.mem_filterMap] at hInner
    rcases hInner with ⟨v, _, hIf⟩
    split at hIf
    · rename_i hAdj
      cases hu : intern verts u with
      | none => simp [hu] at hIf
      | some i' =>
        cases hv : intern verts v with
        | none => simp [hu, hv] at hIf
        | some j' =>
          simp [hu, hv] at hIf
          rcases hIf with ⟨rfl, rfl⟩
          exact ⟨u, v, hu, hv, hAdj⟩
    · cases hIf
  · rintro ⟨u, v, hu, hv, hAdj⟩
    have huMem : u ∈ verts := intern_mem_of_some verts hu
    have hvMem : v ∈ verts := intern_mem_of_some verts hv
    unfold internEdges
    rw [List.mem_flatMap]
    refine ⟨u, huMem, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨v, hvMem, ?_⟩
    simp [hAdj, hu, hv]

/-- **Theorem 4 (`intern_nodes_bounded`)**:
    Every edge `(i, j) ∈ internEdges verts adj` has both endpoints strictly below
    `verts.length` (`NodesBounded`). -/
theorem intern_nodes_bounded {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)] :
    NodesBounded (internEdges verts adj) verts.length := by
  intro i j hMem
  rcases (intern_edges_iff verts adj i j).mp hMem with ⟨u, v, hu, hv, _⟩
  exact ⟨intern_bounded verts hu, intern_bounded verts hv⟩

private theorem reach_endpoints_mem {K : Type} {verts : List K} {adj : Graph K}
    (hCont : GraphContained verts adj) {u v : K} (h : Reach adj u v) :
    u ∈ verts ∧ v ∈ verts := by
  induction h with
  | step e => exact hCont _ _ e
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

private theorem reach_edgeGraph_endpoints_interned {K : Type} [DecidableEq K]
    {verts : List K} {adj : Graph K} [∀ u v, Decidable (adj u v)]
    {i j : Nat} (h : Reach (EdgeGraph (internEdges verts adj)) i j) :
    (∃ u, intern verts u = some i) ∧ (∃ v, intern verts v = some j) := by
  induction h with
  | step e =>
    rcases (intern_edges_iff verts adj _ _).mp e with ⟨u, v, hu, hv, _⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨ih1.1, ih2.2⟩

/-- **Theorem 5 (`intern_reach_iff`)**:
    Reachability in the keyed graph `adj` is logically equivalent to reachability
    in the interned integer edge graph `EdgeGraph (internEdges verts adj)`. -/
theorem intern_reach_iff {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (hCont : GraphContained verts adj)
    {u v : K} {i j : Nat}
    (hu : intern verts u = some i) (hv : intern verts v = some j) :
    Reach adj u v ↔ Reach (EdgeGraph (internEdges verts adj)) i j := by
  constructor
  · intro hReach
    induction hReach generalizing i j with
    | step e =>
      exact Reach.step ((intern_edges_iff verts adj i j).mpr ⟨_, _, hu, hv, e⟩)
    | @trans a b c h1 _ ih1 ih2 =>
      have hbMem : b ∈ verts := (reach_endpoints_mem hCont h1).2
      rcases intern_of_mem verts hbMem with ⟨k, hk⟩
      exact Reach.trans (ih1 hu hk) (ih2 hk hv)
  · intro hReach
    induction hReach generalizing u v with
    | step e =>
      rcases (intern_edges_iff verts adj _ _).mp e with ⟨u', v', hu', hv', hAdj⟩
      have hEqU : u' = u := intern_injective verts hu' hu
      have hEqV : v' = v := intern_injective verts hv' hv
      subst hEqU
      subst hEqV
      exact Reach.step hAdj
    | @trans a b c h1 _ ih1 ih2 =>
      rcases (reach_edgeGraph_endpoints_interned h1).2 with ⟨w, hw⟩
      exact Reach.trans (ih1 hu hw) (ih2 hw hv)

/-- Acyclicity of `adj` is preserved and reflected by vertex interning. -/
theorem intern_acyclic_iff {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (hCont : GraphContained verts adj) :
    Acyclic adj ↔ Acyclic (EdgeGraph (internEdges verts adj)) := by
  constructor
  · intro hAcyc i hii
    rcases (reach_edgeGraph_endpoints_interned hii).1 with ⟨u, hu⟩
    exact hAcyc u ((intern_reach_iff verts adj hCont hu hu).mpr hii)
  · intro hAcyc u huu
    have huMem : u ∈ verts := (reach_endpoints_mem hCont huu).1
    rcases intern_of_mem verts huMem with ⟨i, hi⟩
    exact hAcyc i ((intern_reach_iff verts adj hCont hi hi).mp huu)

/-! ## Section 3: Lifting Acyclicity Guards to Arbitrary Keyed Graphs (`K`) -/

/-- Executable keyed-graph reachability checker mirroring `acyclicity.rs::adj_can_reach`. -/
def adjCanReach {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (src dst : K) : Bool :=
  match intern verts src, intern verts dst with
  | some srcId, some dstId =>
      canReach (internEdges verts adj) verts.length srcId dstId
  | _, _ => false

/-- Executable keyed-graph cycle guard mirroring `acyclicity.rs::adj_would_create_cycle`. -/
def adjWouldCreateCycle {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (fromNode toNode : K) : Bool :=
  match intern verts fromNode, intern verts toNode with
  | some fromId, some toId =>
      wouldCreateCycle (internEdges verts adj) verts.length fromId toId
  | _, _ => decide (fromNode = toNode)

/-- Executable keyed-graph delegation guard mirroring `acyclicity.rs::adj_delegation_is_acyclic`. -/
def adjDelegationIsAcyclic {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (dup canon : K) : Bool :=
  !adjWouldCreateCycle verts adj dup canon

/-- Executable keyed-graph import-DAG guard mirroring
    `acyclicity.rs::adj_import_dag_addition_is_acyclic`. -/
def adjImportDagAdditionIsAcyclic {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (target : K) (consumers targetImports : List K) : Bool :=
  match intern verts target with
  | none => false
  | some targetId =>
      let consumerIds := consumers.filterMap (intern verts)
      let importIds := targetImports.filterMap (intern verts)
      importDagAdditionIsAcyclic (internEdges verts adj) verts.length
        targetId consumerIds importIds

/-- Exact equivalence between executable `adjCanReach` and propositional `Reach adj`
    over arbitrary key types `K`. -/
theorem adj_can_reach_iff_reach {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (hCont : GraphContained verts adj) (src dst : K) :
    adjCanReach verts adj src dst = true ↔ Reach adj src dst := by
  unfold adjCanReach
  cases hSrc : intern verts src with
  | none =>
    constructor
    · intro h; cases h
    · intro hReach
      have hMem := (reach_endpoints_mem hCont hReach).1
      rcases intern_of_mem verts hMem with ⟨i, hi⟩
      rw [hSrc] at hi
      cases hi
  | some srcId =>
    cases hDst : intern verts dst with
    | none =>
      constructor
      · intro h; cases h
      · intro hReach
        have hMem := (reach_endpoints_mem hCont hReach).2
        rcases intern_of_mem verts hMem with ⟨j, hj⟩
        rw [hDst] at hj
        cases hj
    | some dstId =>
      have hBound := intern_nodes_bounded verts adj
      rw [can_reach_iff_reach (internEdges verts adj) verts.length srcId dstId hBound]
      exact (intern_reach_iff verts adj hCont hSrc hDst).symm

/-- **Theorem 6a (`adj_would_create_cycle_sound`)**:
    Soundness of the executable keyed-graph cycle guard lifted from `VeinAcyclicity`
    through the vertex interning bijection: whenever `adjWouldCreateCycle` returns `false`,
    `fromNode ≠ toNode` and `toNode` cannot reach `fromNode` in `adj`. -/
theorem adj_would_create_cycle_sound {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (hCont : GraphContained verts adj)
    (fromNode toNode : K)
    (hFalse : adjWouldCreateCycle verts adj fromNode toNode = false) :
    fromNode ≠ toNode ∧ ¬ Reach adj toNode fromNode := by
  unfold adjWouldCreateCycle at hFalse
  cases hFrom : intern verts fromNode with
  | none =>
    simp [hFrom] at hFalse
    refine ⟨hFalse, ?_⟩
    intro hReach
    have hMem := (reach_endpoints_mem hCont hReach).2
    rcases intern_of_mem verts hMem with ⟨i, hi⟩
    rw [hFrom] at hi
    cases hi
  | some fromId =>
    cases hTo : intern verts toNode with
    | none =>
      simp [hFrom, hTo] at hFalse
      refine ⟨hFalse, ?_⟩
      intro hReach
      have hMem := (reach_endpoints_mem hCont hReach).1
      rcases intern_of_mem verts hMem with ⟨j, hj⟩
      rw [hTo] at hj
      cases hj
    | some toId =>
      simp [hFrom, hTo] at hFalse
      have hBound := intern_nodes_bounded verts adj
      have ⟨hNeId, hNoReachId⟩ :=
        would_create_cycle_sound (internEdges verts adj) verts.length fromId toId hBound hFalse
      refine ⟨?_, ?_⟩
      · intro hEq
        subst hEq
        rw [hFrom] at hTo
        injection hTo with hEqId
        exact hNeId hEqId
      · intro hReach
        exact hNoReachId ((intern_reach_iff verts adj hCont hTo hFrom).mp hReach)

/-- End-to-end keyed-graph delegation acyclicity theorem lifted from `VeinAcyclicity`
    through `adj_would_create_cycle_sound`. -/
theorem adj_delegation_preserves_acyclic {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (hAcyclic : Acyclic adj)
    (hCont : GraphContained verts adj)
    (dup canon : K)
    (hGuard : adjDelegationIsAcyclic verts adj dup canon = true) :
    Acyclic (replaceWithDelegation adj dup canon) := by
  unfold adjDelegationIsAcyclic at hGuard
  have hFalse : adjWouldCreateCycle verts adj dup canon = false := by
    cases hW : adjWouldCreateCycle verts adj dup canon with
    | false => rfl
    | true => simp [hW] at hGuard
  have ⟨hNe, hNoBack⟩ := adj_would_create_cycle_sound verts adj hCont dup canon hFalse
  exact delegation_preserves_acyclic adj dup canon hAcyclic hNe hNoBack

/-- **Theorem 6b (`adj_import_dag_addition_sound`)**:
    Soundness of the executable keyed-graph 5-precondition import-DAG guard lifted
    through the vertex interning bijection to arbitrary key types `K` (`String`, `UnitId`,
    module paths, crate names). -/
theorem adj_import_dag_addition_sound {K : Type} [DecidableEq K]
    (verts : List K) (adj : Graph K) [∀ u v, Decidable (adj u v)]
    (target : K) (consumers targetImports : List K)
    (hAcyclic : Acyclic adj)
    (hCont : GraphContained verts adj)
    (hTarget : target ∈ verts)
    (hConsumers : ∀ c, c ∈ consumers → c ∈ verts)
    (hImports : ∀ d, d ∈ targetImports → d ∈ verts)
    (hGuard : adjImportDagAdditionIsAcyclic verts adj target consumers targetImports = true) :
    Acyclic (addSharedModule adj target (fun c => c ∈ consumers) (fun d => d ∈ targetImports)) := by
  rcases intern_of_mem verts hTarget with ⟨targetId, hTargetId⟩
  unfold adjImportDagAdditionIsAcyclic at hGuard
  rw [hTargetId] at hGuard
  unfold importDagAdditionIsAcyclic at hGuard
  simp only [Bool.and_eq_true, List.all_eq_true] at hGuard
  rcases hGuard with ⟨hConsGuard, hImpGuard⟩
  have hBound := intern_nodes_bounded verts adj
  have hNotSelfConsumer : ¬ (target ∈ consumers) := by
    intro hMem
    have hIdMem : targetId ∈ consumers.filterMap (intern verts) := by
      rw [List.mem_filterMap]
      exact ⟨target, hMem, hTargetId⟩
    have hCheck := hConsGuard targetId hIdMem
    simp at hCheck
  have hNoTargetToConsumer : ∀ c, c ∈ consumers → ¬ Reach adj target c := by
    intro c hcMem hReach
    rcases intern_of_mem verts (hConsumers c hcMem) with ⟨cId, hcId⟩
    have hIdMem : cId ∈ consumers.filterMap (intern verts) := by
      rw [List.mem_filterMap]
      exact ⟨c, hcMem, hcId⟩
    have hCheck := hConsGuard cId hIdMem
    simp only [bne_iff_ne, Bool.not_eq_true'] at hCheck
    have hNoReachId := bfs_guard_sound (internEdges verts adj) verts.length targetId cId hBound hCheck.2
    exact hNoReachId ((intern_reach_iff verts adj hCont hTargetId hcId).mp hReach)
  have hNotSelfImport : ∀ d, d ∈ targetImports → d ≠ target := by
    intro d hdMem hEq
    subst hEq
    have hIdMem : targetId ∈ targetImports.filterMap (intern verts) := by
      rw [List.mem_filterMap]
      exact ⟨d, hdMem, hTargetId⟩
    have hCheck := hImpGuard targetId hIdMem
    simp at hCheck
  have hNoImportToTarget : ∀ d, d ∈ targetImports → ¬ Reach adj d target := by
    intro d hdMem hReach
    rcases intern_of_mem verts (hImports d hdMem) with ⟨dId, hdId⟩
    have hIdMem : dId ∈ targetImports.filterMap (intern verts) := by
      rw [List.mem_filterMap]
      exact ⟨d, hdMem, hdId⟩
    have hCheck := hImpGuard dId hIdMem
    simp only [bne_iff_ne, Bool.not_eq_true'] at hCheck
    have hNoReachId := bfs_guard_sound (internEdges verts adj) verts.length dId targetId hBound hCheck.1.2
    exact hNoReachId ((intern_reach_iff verts adj hCont hdId hTargetId).mp hReach)
  have hNoBackReach : ∀ d c, d ∈ targetImports → c ∈ consumers → d ≠ c ∧ ¬ Reach adj d c := by
    intro d c hdMem hcMem
    rcases intern_of_mem verts (hImports d hdMem) with ⟨dId, hdId⟩
    rcases intern_of_mem verts (hConsumers c hcMem) with ⟨cId, hcId⟩
    have hDIdMem : dId ∈ targetImports.filterMap (intern verts) := by
      rw [List.mem_filterMap]
      exact ⟨d, hdMem, hdId⟩
    have hCIdMem : cId ∈ consumers.filterMap (intern verts) := by
      rw [List.mem_filterMap]
      exact ⟨c, hcMem, hcId⟩
    have hCheck := hImpGuard dId hDIdMem
    have hPair := hCheck.2 cId hCIdMem
    simp only [bne_iff_ne, Bool.not_eq_true'] at hPair
    refine ⟨?_, ?_⟩
    · intro hEq
      subst hEq
      rw [hdId] at hcId
      injection hcId with hEqId
      exact hPair.1 hEqId
    · intro hReach
      have hNoReachId := bfs_guard_sound (internEdges verts adj) verts.length dId cId hBound hPair.2
      exact hNoReachId ((intern_reach_iff verts adj hCont hdId hcId).mp hReach)
  exact import_dag_preserves_acyclic adj target
    (fun c => c ∈ consumers) (fun d => d ∈ targetImports)
    hAcyclic hNotSelfConsumer hNotSelfImport
    hNoTargetToConsumer hNoImportToTarget hNoBackReach

/-! ## Section 4: Concrete Polymorphic Instantiations (`String`, `UnitId`) -/

/-- Mirror of `vein_core::unit_graph::UnitId` demonstrating polymorphic lifting. -/
structure UnitId where
  repo : String
  unit : String
  deriving DecidableEq, Repr

/-- Instantiation of `adj_would_create_cycle_sound` for `K = String` (crate/module names). -/
theorem string_would_create_cycle_sound
    (verts : List String) (adj : Graph String) [∀ u v, Decidable (adj u v)]
    (hCont : GraphContained verts adj)
    (fromMod toMod : String)
    (hFalse : adjWouldCreateCycle verts adj fromMod toMod = false) :
    fromMod ≠ toMod ∧ ¬ Reach adj toMod fromMod :=
  adj_would_create_cycle_sound verts adj hCont fromMod toMod hFalse

/-- Instantiation of `adj_import_dag_addition_sound` for `K = UnitId` (workspace units). -/
theorem unit_id_import_dag_addition_sound
    (verts : List UnitId) (adj : Graph UnitId) [∀ u v, Decidable (adj u v)]
    (target : UnitId) (consumers targetImports : List UnitId)
    (hAcyclic : Acyclic adj)
    (hCont : GraphContained verts adj)
    (hTarget : target ∈ verts)
    (hConsumers : ∀ c, c ∈ consumers → c ∈ verts)
    (hImports : ∀ d, d ∈ targetImports → d ∈ verts)
    (hGuard : adjImportDagAdditionIsAcyclic verts adj target consumers targetImports = true) :
    Acyclic (addSharedModule adj target (fun c => c ∈ consumers) (fun d => d ∈ targetImports)) :=
  adj_import_dag_addition_sound verts adj target consumers targetImports
    hAcyclic hCont hTarget hConsumers hImports hGuard

end VeinInterning
