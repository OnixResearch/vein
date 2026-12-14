/-!
# Machine-Verified Formal Soundness Proof of Vein's Anti-Unification, Capture-Avoidance & Alpha-Equivalence

Standalone Lean 4.36.0 development (zero `sorry`, zero `admit`, zero custom `axiom`,
zero external Mathlib dependencies) formalizing the soundness of `OnixResearch/vein`'s
anti-unification and scope-aware alpha-normalization engines
(`crates/vein-core/src/extract/anti_unify.rs`,
 `crates/vein-core/src/extract/lean_anti_unify.rs`,
 `crates/vein-core/src/extract/equivalence.rs`, and
 `crates/vein-core/src/normalize.rs`):

- **Part A — Structured Term & Binder Model + Scoped Substitution**:
  Inductive term AST (`Term`) with variables, typed literals (`Nat`/`Int`/`Bool`/`String`),
  ground types, free primitive operators, binary operations, `let`-binders, and lambdas;
  `freeVars`, `boundVars`, `allVars`, and shadowing-respecting substitution `subst`.
- **Part B — Anti-Unification Algorithm & Round-Trip Theorems**:
  Computable pairwise (`antiUnifyPair`) and `n`-way (`antiUnifyList`) anti-unifiers with
  guaranteed-fresh parameter naming disjoint from all existing identifiers, hole
  deduplication for recurring divergent tuples, an explicit hole-position guard forbidding
  binder-LHS abstraction, and a bounded parameter cap `maxP`.
  Proven theorems:
  1. `anti_unify_roundtrip_left` & `anti_unify_roundtrip_right` (plus `anti_unify_list_roundtrip`)
  2. `anti_unify_arity_bounded` (plus `anti_unify_list_arity_bounded`)
  3. `anti_unify_params_distinct` (plus `anti_unify_list_params_distinct`)
  4. `subst_closed_commutes_with_binders` & `fresh_hole_no_capture`
  5. `binder_lhs_never_abstracted` & `allocHole_dedup_reuses_param`
- **Part C — Scope-Aware Alpha-Normalization Soundness**:
  Lexical-scope alpha-normalization `alphaNorm` (mapping bound variables to positional
  binder indices with inner-shadows-outer resolution while preserving free variables
  verbatim), non-circular denotational semantics `eval`, and the soundness theorem
  `alpha_norm_eq_implies_eval_eq` (plus the combined `alpha_equiv_anti_unify_eval_sound`).
-/

namespace VeinAntiUnifySound

/-! ## Part A: Structured Term & Binder Model + Scoped Substitution -/

/-- Typed literal constants supported by Vein's Rust and Lean anti-unifiers. -/
inductive Lit where
  | nat (n : Nat)
  | int (z : Int)
  | bool (b : Bool)
  | str (s : String)
  deriving DecidableEq, Repr

/-- Concrete ground type atoms abstractable in polymorphic type-hole positions. -/
inductive GroundTy where
  | nat
  | int
  | bool
  | str
  | named (name : String)
  deriving DecidableEq, Repr

/-- Pure primitive binary operators abstractable in operator-hole positions. -/
inductive BinOp where
  | add
  | sub
  | mul
  | eq
  | and
  | or
  | named (name : String)
  deriving DecidableEq, Repr

/-- Compatibility class of an anti-unification hole (mirrors `LeanLiteralType` / `hole_type`). -/
inductive HoleKind where
  | litNat
  | litInt
  | litBool
  | litStr
  | groundTy
  | binOp
  deriving DecidableEq, Repr

/-- Map a literal to its unambiguous hole kind. -/
def Lit.kind : Lit → HoleKind
  | .nat _ => .litNat
  | .int _ => .litInt
  | .bool _ => .litBool
  | .str _ => .litStr

/-- Core structured term AST with lexical binders (`letIn` and `lam`). -/
inductive Term where
  | var (x : String)
  | lit (l : Lit)
  | ty (t : GroundTy)
  | op (o : BinOp)
  | binOp (op : Term) (e₁ e₂ : Term)
  | letIn (x : String) (val body : Term)
  | lam (x : String) (body : Term)
  deriving DecidableEq, Repr

/-- Convenience constructor for a binary operation with a concrete primitive operator. -/
def Term.mkBinOp (o : BinOp) (e₁ e₂ : Term) : Term :=
  .binOp (.op o) e₁ e₂

/-- Classify closed atomic terms eligible for hole abstraction. -/
def Term.holeKind? : Term → Option HoleKind
  | .lit l => some l.kind
  | .ty _ => some .groundTy
  | .op _ => some .binOp
  | _ => none

/-- Free variables occurring in a term, respecting shadowing at `letIn` and `lam`. -/
def freeVars : Term → List String
  | .var x => [x]
  | .lit _ => []
  | .ty _ => []
  | .op _ => []
  | .binOp op e₁ e₂ => freeVars op ++ freeVars e₁ ++ freeVars e₂
  | .letIn x val body => freeVars val ++ (freeVars body).filter (· != x)
  | .lam x body => (freeVars body).filter (· != x)

/-- Bound variable names introduced by `letIn` and `lam` binders inside a term. -/
def boundVars : Term → List String
  | .var _ => []
  | .lit _ => []
  | .ty _ => []
  | .op _ => []
  | .binOp op e₁ e₂ => boundVars op ++ boundVars e₁ ++ boundVars e₂
  | .letIn x val body => x :: (boundVars val ++ boundVars body)
  | .lam x body => x :: boundVars body

/-- Every variable identifier (free or bound) appearing anywhere in a term. -/
def allVars (t : Term) : List String :=
  freeVars t ++ boundVars t

/-- A term is closed when it has no free variables. -/
def isClosed (t : Term) : Prop :=
  freeVars t = []

theorem isClosed_lit (l : Lit) : isClosed (.lit l) := rfl
theorem isClosed_ty (t : GroundTy) : isClosed (.ty t) := rfl
theorem isClosed_op (o : BinOp) : isClosed (.op o) := rfl

theorem holeKind_isSome_implies_closed {t : Term} {k : HoleKind}
    (h : t.holeKind? = some k) : isClosed t ∧ boundVars t = [] := by
  cases t with
  | lit _ => exact ⟨rfl, rfl⟩
  | ty _ => exact ⟨rfl, rfl⟩
  | op _ => exact ⟨rfl, rfl⟩
  | var _ | binOp _ _ _ | letIn _ _ _ | lam _ _ => simp [Term.holeKind?] at h

theorem mem_allVars_of_mem_freeVars {t : Term} {x : String}
    (h : x ∈ freeVars t) : x ∈ allVars t :=
  List.mem_append_left _ h

theorem mem_allVars_of_mem_boundVars {t : Term} {x : String}
    (h : x ∈ boundVars t) : x ∈ allVars t :=
  List.mem_append_right _ h

theorem allVars_binOp_op {op e₁ e₂ : Term} {v : String}
    (h : v ∈ allVars op) : v ∈ allVars (.binOp op e₁ e₂) := by
  simp only [allVars, freeVars, boundVars, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inl h))

theorem allVars_binOp_left {op e₁ e₂ : Term} {v : String}
    (h : v ∈ allVars e₁) : v ∈ allVars (.binOp op e₁ e₂) := by
  simp only [allVars, freeVars, boundVars, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr (Or.inl (Or.inr h))

theorem allVars_binOp_right {op e₁ e₂ : Term} {v : String}
    (h : v ∈ allVars e₂) : v ∈ allVars (.binOp op e₁ e₂) := by
  simp only [allVars, freeVars, boundVars, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

theorem allVars_letIn_binder (x : String) (val body : Term) :
    x ∈ allVars (.letIn x val body) := by
  simp [allVars, boundVars]

theorem allVars_letIn_val {x : String} {val body : Term} {v : String}
    (h : v ∈ allVars val) : v ∈ allVars (.letIn x val body) := by
  simp only [allVars, freeVars, boundVars, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem allVars_letIn_body {x : String} {val body : Term} {v : String}
    (h : v ∈ allVars body) : v ∈ allVars (.letIn x val body) := by
  simp only [allVars, freeVars, boundVars, List.mem_append, List.mem_cons, List.mem_filter,
    bne_iff_ne] at h ⊢
  rcases h with h | h
  · by_cases hEq : v = x
    · exact Or.inr (Or.inl hEq)
    · exact Or.inl (Or.inr ⟨h, hEq⟩)
  · exact Or.inr (Or.inr (Or.inr h))

theorem allVars_lam_binder (x : String) (body : Term) :
    x ∈ allVars (.lam x body) := by
  simp [allVars, boundVars]

theorem allVars_lam_body {x : String} {body : Term} {v : String}
    (h : v ∈ allVars body) : v ∈ allVars (.lam x body) := by
  simp only [allVars, freeVars, boundVars, List.mem_append, List.mem_cons, List.mem_filter,
    bne_iff_ne] at h ⊢
  rcases h with h | h
  · by_cases hEq : v = x
    · exact Or.inr (Or.inl hEq)
    · exact Or.inl ⟨h, hEq⟩
  · exact Or.inr (Or.inr h)

/-! ### Scoped Substitution -/

/-- Left-to-right association-list lookup for substitution environments. -/
def lookupEnv (env : List (String × Term)) (x : String) : Option Term :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else lookupEnv rest x

/-- Drop bindings shadowed by binder `x` from a substitution environment. -/
def removeKey (env : List (String × Term)) (x : String) : List (String × Term) :=
  env.filter (fun kv => kv.1 != x)

/-- Scoped substitution respecting lexical shadowing at `letIn` and `lam` binders. -/
def subst (env : List (String × Term)) : Term → Term
  | .var x =>
      match lookupEnv env x with
      | some t => t
      | none => .var x
  | .lit l => .lit l
  | .ty t => .ty t
  | .op o => .op o
  | .binOp op e₁ e₂ => .binOp (subst env op) (subst env e₁) (subst env e₂)
  | .letIn x val body => .letIn x (subst env val) (subst (removeKey env x) body)
  | .lam x body => .lam x (subst (removeKey env x) body)

theorem lookupEnv_none_of_not_mem {env : List (String × Term)} {x : String}
    (h : x ∉ env.map Prod.fst) : lookupEnv env x = none := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k == x) = false := beq_false_of_ne (Ne.symm h.1)
    simp only [lookupEnv, hne]
    exact ih h.2

theorem mem_of_lookupEnv_some {env : List (String × Term)} {x : String} {t : Term}
    (h : lookupEnv env x = some t) : (x, t) ∈ env := by
  induction env with
  | nil => simp [lookupEnv] at h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [lookupEnv] at h
    by_cases hEq : k = x
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hne : (k == x) = false := beq_false_of_ne hEq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem mem_keys_of_lookupEnv_some {env : List (String × Term)} {x : String} {t : Term}
    (h : lookupEnv env x = some t) : x ∈ env.map Prod.fst :=
  List.mem_map.mpr ⟨(x, t), mem_of_lookupEnv_some h, rfl⟩

theorem lookupEnv_eq_some_of_nodup {env : List (String × Term)} {x : String} {t : Term}
    (hNodup : (env.map Prod.fst).Nodup) (hMem : (x, t) ∈ env) :
    lookupEnv env x = some t := by
  induction env with
  | nil => cases hMem
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with hHead | hTail
    · injection hHead with hk hv
      subst hk; subst hv
      simp [lookupEnv]
    · have hkMem : x ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(x, t), hTail, rfl⟩
      have hne : k ≠ x := fun hEq => hNodup.1 (hEq ▸ hkMem)
      have hbeq : (k == x) = false := beq_false_of_ne hne
      simp only [lookupEnv, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hNodup.2 hTail

theorem removeKey_eq_self_of_not_mem {env : List (String × Term)} {x : String}
    (h : x ∉ env.map Prod.fst) : removeKey env x = env := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k != x) = true := bne_iff_ne.mpr (Ne.symm h.1)
    simp only [removeKey, List.filter_cons, hne, ↓reduceIte]
    exact congrArg ((k, v) :: ·) (ih h.2)

theorem lookupEnv_removeKey_self (env : List (String × Term)) (x : String) :
    lookupEnv (removeKey env x) x = none := by
  apply lookupEnv_none_of_not_mem
  intro hMem
  rcases List.mem_map.mp hMem with ⟨⟨k, v⟩, hFilt, hEq⟩
  simp only [removeKey, List.mem_filter, bne_iff_ne] at hFilt
  exact hFilt.2 hEq

theorem lookupEnv_removeKey_of_ne (env : List (String × Term)) {x y : String} (hne : y ≠ x) :
    lookupEnv (removeKey env x) y = lookupEnv env y := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    by_cases hkx : k = x
    · subst hkx
      have hne1 : (k != k) = false := by simp
      have hne2 : (k == y) = false := beq_false_of_ne (Ne.symm hne)
      simp only [removeKey, List.filter_cons, hne1, Bool.false_eq_true, ↓reduceIte,
        lookupEnv, hne2]
      exact ih
    · have hne1 : (k != x) = true := bne_iff_ne.mpr hkx
      simp only [removeKey, List.filter_cons, hne1, ↓reduceIte, lookupEnv]
      by_cases hky : k = y
      · subst hky; simp
      · have hne2 : (k == y) = false := beq_false_of_ne hky
        simp only [hne2, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem mem_keys_removeKey {env : List (String × Term)} {x k : String}
    (h : k ∈ (removeKey env x).map Prod.fst) : k ∈ env.map Prod.fst ∧ k ≠ x := by
  rcases List.mem_map.mp h with ⟨⟨k', v⟩, hFilt, hEq⟩
  simp only [removeKey, List.mem_filter, bne_iff_ne] at hFilt
  subst hEq
  exact ⟨List.mem_map.mpr ⟨(k', v), hFilt.1, rfl⟩, hFilt.2⟩

theorem subst_nil (t : Term) : subst [] t = t := by
  induction t with
  | var _ | lit _ | ty _ | op _ => rfl
  | binOp _ _ _ ihOp ih1 ih2 => simp [subst, ihOp, ih1, ih2]
  | letIn _ _ _ ihV ihB => simp [subst, removeKey, ihV, ihB]
  | lam _ _ ihB => simp [subst, removeKey, ihB]

/-- Substituting an environment whose keys are disjoint from `freeVars t` leaves `t` unchanged. -/
theorem subst_eq_self_of_disjoint (env : List (String × Term)) (t : Term)
    (hDisj : ∀ x ∈ freeVars t, x ∉ env.map Prod.fst) :
    subst env t = t := by
  induction t generalizing env with
  | var x =>
    have hx : x ∉ env.map Prod.fst := hDisj x List.mem_cons_self
    simp [subst, lookupEnv_none_of_not_mem hx]
  | lit _ | ty _ | op _ => rfl
  | binOp op e₁ e₂ ihOp ih1 ih2 =>
    simp only [subst]
    rw [ihOp env, ih1 env, ih2 env]
    · intro x hx; exact hDisj x (by simp [freeVars, hx])
    · intro x hx; exact hDisj x (by simp [freeVars, hx])
    · intro x hx; exact hDisj x (by simp [freeVars, hx])
  | letIn x val body ihV ihB =>
    simp only [subst]
    rw [ihV env, ihB (removeKey env x)]
    · intro y hy hMem
      rcases mem_keys_removeKey hMem with ⟨hInEnv, hyNe⟩
      exact hDisj y (by simp [freeVars, hy, hyNe]) hInEnv
    · intro y hy; exact hDisj y (by simp [freeVars, hy])
  | lam x body ihB =>
    simp only [subst]
    rw [ihB (removeKey env x)]
    intro y hy hMem
    rcases mem_keys_removeKey hMem with ⟨hInEnv, hyNe⟩
    exact hDisj y (by simp [freeVars, hy, hyNe]) hInEnv

theorem subst_closed_eq_self (env : List (String × Term)) {t : Term} (hClosed : isClosed t) :
    subst env t = t :=
  subst_eq_self_of_disjoint env t (by intro x hx; simp [isClosed] at hClosed; simp [hClosed] at hx)

private theorem lookupEnv_some_of_mem_keys {env : List (String × Term)} {x : String}
    (h : x ∈ env.map Prod.fst) : ∃ w, lookupEnv env x = some w := by
  induction env with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons] at h
    by_cases hkx : k' = x
    · subst hkx; exact ⟨v', by simp [lookupEnv]⟩
    · rcases h with hEq | hTail
      · exact absurd hEq.symm hkx
      · have hbeq : (k' == x) = false := beq_false_of_ne hkx
        simp only [lookupEnv, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih hTail

/-- Substituting closed values never introduces any new free variables (zero capture). -/
theorem freeVars_subst_closed (env : List (String × Term))
    (hClosedEnv : ∀ kv ∈ env, isClosed kv.2) (t : Term) :
    ∀ y ∈ freeVars (subst env t), y ∈ freeVars t ∧ y ∉ env.map Prod.fst := by
  induction t generalizing env with
  | var x =>
    intro y hy
    simp only [subst] at hy
    cases hLk : lookupEnv env x with
    | none =>
      simp only [hLk, freeVars, List.mem_singleton] at hy
      subst hy
      refine ⟨by simp [freeVars], ?_⟩
      intro hIn
      rcases lookupEnv_some_of_mem_keys hIn with ⟨w, hw⟩
      rw [hLk] at hw
      cases hw
    | some v =>
      rw [hLk] at hy
      have hClosedV : freeVars v = [] := hClosedEnv (x, v) (mem_of_lookupEnv_some hLk)
      rw [hClosedV] at hy
      cases hy
  | lit _ | ty _ | op _ =>
    intro y hy; cases hy
  | binOp op e₁ e₂ ihOp ih1 ih2 =>
    intro y hy
    simp only [subst, freeVars, List.mem_append] at hy ⊢
    rcases hy with (hy | hy) | hy
    · rcases ihOp env hClosedEnv y hy with ⟨h1, h2⟩
      exact ⟨Or.inl (Or.inl h1), h2⟩
    · rcases ih1 env hClosedEnv y hy with ⟨h1, h2⟩
      exact ⟨Or.inl (Or.inr h1), h2⟩
    · rcases ih2 env hClosedEnv y hy with ⟨h1, h2⟩
      exact ⟨Or.inr h1, h2⟩
  | letIn x val body ihV ihB =>
    intro y hy
    simp only [subst, freeVars, List.mem_append, List.mem_filter, bne_iff_ne] at hy ⊢
    rcases hy with hy | ⟨hy, hyNe⟩
    · rcases ihV env hClosedEnv y hy with ⟨h1, h2⟩
      exact ⟨Or.inl h1, h2⟩
    · have hClosedRem : ∀ kv ∈ removeKey env x, isClosed kv.2 := by
        intro kv hkv
        simp only [removeKey, List.mem_filter] at hkv
        exact hClosedEnv kv hkv.1
      rcases ihB (removeKey env x) hClosedRem y hy with ⟨h1, h2⟩
      refine ⟨Or.inr ⟨h1, hyNe⟩, ?_⟩
      intro hIn
      apply h2
      rcases List.mem_map.mp hIn with ⟨⟨k, v⟩, hMem, hEq⟩
      subst hEq
      exact List.mem_map.mpr ⟨(k, v), List.mem_filter.mpr ⟨hMem, bne_iff_ne.mpr hyNe⟩, rfl⟩
  | lam x body ihB =>
    intro y hy
    simp only [subst, freeVars, List.mem_filter, bne_iff_ne] at hy ⊢
    rcases hy with ⟨hy, hyNe⟩
    have hClosedRem : ∀ kv ∈ removeKey env x, isClosed kv.2 := by
      intro kv hkv
      simp only [removeKey, List.mem_filter] at hkv
      exact hClosedEnv kv hkv.1
    rcases ihB (removeKey env x) hClosedRem y hy with ⟨h1, h2⟩
    refine ⟨⟨h1, hyNe⟩, ?_⟩
    intro hIn
    apply h2
    rcases List.mem_map.mp hIn with ⟨⟨k, v⟩, hMem, hEq⟩
    subst hEq
    exact List.mem_map.mpr ⟨(k, v), List.mem_filter.mpr ⟨hMem, bne_iff_ne.mpr hyNe⟩, rfl⟩

/-- Syntactic commutation of closed-value substitution over fresh parameters with enclosing
    `letIn` and `lam` binders (no shadowing loss and no binder capture). -/
theorem subst_closed_commutes_with_binders (env : List (String × Term)) (x : String)
    (val body : Term) (hFresh : x ∉ env.map Prod.fst) :
    subst env (.letIn x val body) = .letIn x (subst env val) (subst env body) ∧
    subst env (.lam x body) = .lam x (subst env body) := by
  have hRem : removeKey env x = env := removeKey_eq_self_of_not_mem hFresh
  exact ⟨by simp [subst, hRem], by simp [subst, hRem]⟩

/-- Substituting closed values for fresh parameters (disjoint from `x` and all binders of `body`)
    commutes with single-variable substitution `subst [(x, arg)]`. -/
theorem subst_closed_commutes_with_single_subst (env : List (String × Term))
    (x : String) (arg body : Term)
    (hClosedEnv : ∀ kv ∈ env, isClosed kv.2)
    (hFreshX : x ∉ env.map Prod.fst)
    (hFreshBinders : ∀ b ∈ boundVars body, b ∉ env.map Prod.fst) :
    subst env (subst [(x, arg)] body) = subst [(x, subst env arg)] (subst env body) := by
  induction body with
  | var y =>
    by_cases hxy : x = y
    · subst hxy
      simp [subst, lookupEnv, lookupEnv_none_of_not_mem hFreshX]
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [subst, lookupEnv, hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hLk : lookupEnv env y with
      | none => simp [subst, lookupEnv, hbeq]
      | some v =>
        have hClosedV : isClosed v := hClosedEnv (y, v) (mem_of_lookupEnv_some hLk)
        symm
        exact subst_closed_eq_self [(x, subst env arg)] hClosedV
  | lit _ | ty _ | op _ => rfl
  | binOp op e₁ e₂ ihOp ih1 ih2 =>
    simp only [subst]
    rw [ihOp, ih1, ih2]
    · intro b hb; exact hFreshBinders b (by simp [boundVars, hb])
    · intro b hb; exact hFreshBinders b (by simp [boundVars, hb])
    · intro b hb; exact hFreshBinders b (by simp [boundVars, hb])
  | letIn z v b ihV ihB =>
    have hzFresh : z ∉ env.map Prod.fst := hFreshBinders z (by simp [boundVars])
    have hRemEnv : removeKey env z = env := removeKey_eq_self_of_not_mem hzFresh
    have hV : subst env (subst [(x, arg)] v) = subst [(x, subst env arg)] (subst env v) :=
      ihV (fun c hc => hFreshBinders c (by simp [boundVars, hc]))
    simp only [subst, hRemEnv]
    by_cases hxz : x = z
    · subst hxz
      have hRem1 : removeKey [(x, arg)] x = [] := by simp [removeKey]
      have hRem2 : removeKey [(x, subst env arg)] x = [] := by simp [removeKey]
      rw [hRem1, hRem2, subst_nil, subst_nil, hV]
    · have hRem1 : removeKey [(x, arg)] z = [(x, arg)] :=
        removeKey_eq_self_of_not_mem (by simp [Ne.symm hxz])
      have hRem2 : removeKey [(x, subst env arg)] z = [(x, subst env arg)] :=
        removeKey_eq_self_of_not_mem (by simp [Ne.symm hxz])
      rw [hRem1, hRem2, hV, ihB (fun c hc => hFreshBinders c (by simp [boundVars, hc]))]
  | lam z b ihB =>
    have hzFresh : z ∉ env.map Prod.fst := hFreshBinders z (by simp [boundVars])
    have hRemEnv : removeKey env z = env := removeKey_eq_self_of_not_mem hzFresh
    simp only [subst, hRemEnv]
    by_cases hxz : x = z
    · subst hxz
      have hRem1 : removeKey [(x, arg)] x = [] := by simp [removeKey]
      have hRem2 : removeKey [(x, subst env arg)] x = [] := by simp [removeKey]
      rw [hRem1, hRem2, subst_nil, subst_nil]
    · have hRem1 : removeKey [(x, arg)] z = [(x, arg)] :=
        removeKey_eq_self_of_not_mem (by simp [Ne.symm hxz])
      have hRem2 : removeKey [(x, subst env arg)] z = [(x, subst env arg)] :=
        removeKey_eq_self_of_not_mem (by simp [Ne.symm hxz])
      rw [hRem1, hRem2, ihB (fun c hc => hFreshBinders c (by simp [boundVars, hc]))]

/-! ## Part B: Anti-Unification Algorithm & Round-Trip Theorems -/

/-! ### Guaranteed-Fresh, Injective Parameter Name Generator -/

/-- Decimal ASCII digit for `0 ≤ d < 10`. -/
def digitChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

private theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : digitChar a = digitChar b) : a = b := by
  have : ∀ x : Fin 10, ∀ y : Fin 10, digitChar x.1 = digitChar y.1 → x.1 = y.1 := by decide
  exact this ⟨a, ha⟩ ⟨b, hb⟩ h

/-- Least-significant-first decimal digit list (always non-empty). -/
def natDigitsRev (n : Nat) : List Char :=
  if h : n < 10 then
    [digitChar n]
  else
    digitChar (n % 10) :: natDigitsRev (n / 10)
termination_by n
decreasing_by omega

private theorem natDigitsRev_ne_nil (n : Nat) : natDigitsRev n ≠ [] := by
  unfold natDigitsRev
  split <;> simp

private theorem natDigitsRev_inj : ∀ a b : Nat, natDigitsRev a = natDigitsRev b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    unfold natDigitsRev at h
    split at h
    · rename_i ha
      split at h
      · rename_i hb
        injection h with hc _
        exact digitChar_inj ha hb hc
      · rename_i hb
        injection h with _ hTail
        exact absurd hTail.symm (natDigitsRev_ne_nil (b / 10))
    · rename_i ha
      split at h
      · rename_i hb
        injection h with _ hTail
        exact absurd hTail (natDigitsRev_ne_nil (a / 10))
      · rename_i hb
        injection h with hc hTail
        have hMod : a % 10 = b % 10 := digitChar_inj (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) hc
        have hDiv : a / 10 = b / 10 := ih (a / 10) (by omega) (b / 10) hTail
        omega

/-- Human-readable decimal tag for hole indices (`0` → `"0"`, `12` → `"12"`). -/
def natTag (n : Nat) : String :=
  String.ofList (natDigitsRev n).reverse

private theorem string_toList_inj {s₁ s₂ : String} (h : s₁.toList = s₂.toList) : s₁ = s₂ := by
  have h1 : String.ofList s₁.toList = s₁ := String.ofList_toList
  have h2 : String.ofList s₂.toList = s₂ := String.ofList_toList
  rw [← h1, ← h2, h]

theorem natTag_inj {a b : Nat} (h : natTag a = natTag b) : a = b := by
  have hL : (natTag a).toList = (natTag b).toList := congrArg String.toList h
  simp only [natTag, String.toList_ofList] at hL
  have hRev : natDigitsRev a = natDigitsRev b := by
    have hR := congrArg List.reverse hL
    simpa using hR
  exact natDigitsRev_inj a b hRev

/-- Maximum string length across a list of identifiers to avoid. -/
def maxStrLen (xs : List String) : Nat :=
  xs.foldl (fun acc s => Nat.max acc s.length) 0

private theorem foldl_max_ge_init (xs : List String) (init : Nat) :
    init ≤ xs.foldl (fun acc s => Nat.max acc s.length) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x.length) (ih (Nat.max init x.length))

private theorem le_foldl_max_of_mem {xs : List String} {s : String} (init : Nat)
    (hMem : s ∈ xs) : s.length ≤ xs.foldl (fun acc t => Nat.max acc t.length) init := by
  induction xs generalizing init with
  | nil => cases hMem
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hMem with hEq | hTail
    · subst hEq
      exact Nat.le_trans (Nat.le_max_right init s.length) (foldl_max_ge_init rest _)
    · exact ih (Nat.max init x.length) hTail

theorem length_le_maxStrLen_of_mem {xs : List String} {s : String} (hMem : s ∈ xs) :
    s.length ≤ maxStrLen xs :=
  le_foldl_max_of_mem 0 hMem

/-- Pad `fresh` with `'_'` strictly beyond the longest identifier in `avoid`
    (mirroring `anti_unify.rs`'s underscore-padding loop). -/
def safePrefix (fresh : String) (avoid : List String) : String :=
  fresh ++ String.ofList (List.replicate (maxStrLen avoid + 1) '_')

/-- Deterministic fresh hole parameter name `<base>_<idx>`. -/
def freshParam (base : String) (idx : Nat) : String :=
  base ++ "_" ++ natTag idx

private theorem string_ofList_length (l : List Char) : (String.ofList l).length = l.length := by
  rw [← String.length_toList, String.toList_ofList]

theorem freshParam_not_mem_avoid (fresh : String) (avoid : List String) (idx : Nat) :
    freshParam (safePrefix fresh avoid) idx ∉ avoid := by
  intro hMem
  have hLe : (freshParam (safePrefix fresh avoid) idx).length ≤ maxStrLen avoid :=
    length_le_maxStrLen_of_mem hMem
  have hGt : maxStrLen avoid < (freshParam (safePrefix fresh avoid) idx).length := by
    simp only [freshParam, safePrefix, String.length_append, string_ofList_length,
      List.length_replicate]
    omega
  omega

theorem freshParam_injective (base : String) {i j : Nat}
    (h : freshParam base i = freshParam base j) : i = j := by
  have hL : (freshParam base i).toList = (freshParam base j).toList := congrArg String.toList h
  simp only [freshParam, String.toList_append] at hL
  have hTagL : (natTag i).toList = (natTag j).toList :=
    List.append_cancel_left hL
  exact natTag_inj (string_toList_inj hTagL)

/-! ### Hole-Position Guard -/

/-- Syntactic position class checked before introducing an anti-unification hole. -/
inductive HolePos where
  /-- Plain expression or type position (literals, ground types, free ops allowed). -/
  | expr
  /-- Operator slot of `binOp` (only free primitive operators allowed). -/
  | op
  /-- Binder LHS position (`let x = ...` / `fun x => ...`): NEVER abstractable! -/
  | binderLhs
  deriving DecidableEq, Repr

/-- Hole-position guard: only abstract matching-kind closed literals, ground types, or free
    operators in non-binder positions; NEVER abstract binder LHS or variables. -/
def canAbstractAt (pos : HolePos) (t₁ t₂ : Term) : Option HoleKind :=
  match pos with
  | .binderLhs => none
  | .op =>
      match t₁, t₂ with
      | .op _, .op _ => some .binOp
      | _, _ => none
  | .expr =>
      match t₁.holeKind?, t₂.holeKind? with
      | some k₁, some k₂ => if k₁ == k₂ then some k₁ else none
      | _, _ => none

theorem binder_lhs_never_abstracted (t₁ t₂ : Term) :
    canAbstractAt .binderLhs t₁ t₂ = none := rfl

theorem canAbstractAt_closed {pos : HolePos} {t₁ t₂ : Term} {k : HoleKind}
    (h : canAbstractAt pos t₁ t₂ = some k) :
    isClosed t₁ ∧ boundVars t₁ = [] ∧ isClosed t₂ ∧ boundVars t₂ = [] := by
  cases pos with
  | binderLhs => simp [canAbstractAt] at h
  | op =>
    cases t₁ <;> cases t₂ <;> simp [canAbstractAt] at h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | expr =>
    simp only [canAbstractAt] at h
    cases hk1 : t₁.holeKind? with
    | none => simp [hk1] at h
    | some k1 =>
      cases hk2 : t₂.holeKind? with
      | none => simp [hk1, hk2] at h
      | some k2 =>
        have hc1 := holeKind_isSome_implies_closed hk1
        have hc2 := holeKind_isSome_implies_closed hk2
        exact ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩

/-! ### Pairwise Anti-Unification (`antiUnifyPair`) with Deduplication & Cap -/

/-- One synthesized anti-unification hole entry. -/
structure HoleEntry where
  param : String
  kind : HoleKind
  leftVal : Term
  rightVal : Term
  deriving DecidableEq, Repr

/-- Mutable traversal state accumulating deduplicated holes in left-to-right order. -/
structure AUState where
  holes : List HoleEntry
  deriving DecidableEq, Repr

/-- Successful pairwise anti-unification result. -/
structure AntiUnifyResult where
  template : Term
  params : List String
  leftArgs : List (String × Term)
  rightArgs : List (String × Term)
  holes : List HoleEntry
  deriving DecidableEq, Repr

/-- Instantiate an anti-unified template with a concrete argument binding list. -/
def instantiate (template : Term) (args : List (String × Term)) : Term :=
  subst args template

/-- Look up an existing hole matching the exact divergent pair `(l, r)` for deduplication. -/
def findHole? (holes : List HoleEntry) (l r : Term) : Option String :=
  match holes with
  | [] => none
  | h :: rest =>
      if h.leftVal == l && h.rightVal == r then some h.param
      else findHole? rest l r

/-- Reuse an existing hole parameter for `(l, r)` if already seen, or allocate a fresh one
    subject to the `maxP` parameter cap. -/
def allocHole (maxP : Nat) (base : String) (st : AUState) (k : HoleKind) (l r : Term) :
    Option (String × AUState) :=
  match findHole? st.holes l r with
  | some p => some (p, st)
  | none =>
      if st.holes.length < maxP then
        let p := freshParam base st.holes.length
        let entry : HoleEntry := { param := p, kind := k, leftVal := l, rightVal := r }
        some (p, { holes := st.holes ++ [entry] })
      else
        none

/-- Core recursive pairwise anti-unifier with deduplication, hole-position guard, and cap. -/
def antiUnifyAux (maxP : Nat) (base : String) (pos : HolePos) (st : AUState) :
    Term → Term → Option (Term × AUState)
  | t₁, t₂ =>
      if t₁ == t₂ then
        some (t₁, st)
      else
        match canAbstractAt pos t₁ t₂ with
        | some k =>
            match allocHole maxP base st k t₁ t₂ with
            | some (p, st') => some (.var p, st')
            | none => none
        | none =>
            match t₁, t₂ with
            | .binOp op₁ a₁ b₁, .binOp op₂ a₂ b₂ =>
                match antiUnifyAux maxP base .op st op₁ op₂ with
                | none => none
                | some (tOp, st₁) =>
                    match antiUnifyAux maxP base .expr st₁ a₁ a₂ with
                    | none => none
                    | some (tA, st₂) =>
                        match antiUnifyAux maxP base .expr st₂ b₁ b₂ with
                        | none => none
                        | some (tB, st₃) => some (.binOp tOp tA tB, st₃)
            | .letIn x₁ v₁ b₁, .letIn x₂ v₂ b₂ =>
                if x₁ == x₂ then
                  match antiUnifyAux maxP base .expr st v₁ v₂ with
                  | none => none
                  | some (tV, st₁) =>
                      match antiUnifyAux maxP base .expr st₁ b₁ b₂ with
                      | none => none
                      | some (tB, st₂) => some (.letIn x₁ tV tB, st₂)
                else
                  none
            | .lam x₁ b₁, .lam x₂ b₂ =>
                if x₁ == x₂ then
                  match antiUnifyAux maxP base .expr st b₁ b₂ with
                  | none => none
                  | some (tB, st₁) => some (.lam x₁ tB, st₁)
                else
                  none
            | _, _ => none

/-- Convert hole entries into left-side substitution bindings. -/
def leftEnv (holes : List HoleEntry) : List (String × Term) :=
  holes.map (fun h => (h.param, h.leftVal))

/-- Convert hole entries into right-side substitution bindings. -/
def rightEnv (holes : List HoleEntry) : List (String × Term) :=
  holes.map (fun h => (h.param, h.rightVal))

/-- Top-level pairwise anti-unifier with guaranteed-fresh parameter names, hole deduplication,
    hole-position guard, and bounded arity `≤ maxP`. -/
def antiUnifyPair (maxP : Nat) (fresh : String) (t₁ t₂ : Term) : Option AntiUnifyResult :=
  let avoid := allVars t₁ ++ allVars t₂
  let base := safePrefix fresh avoid
  match antiUnifyAux maxP base .expr { holes := [] } t₁ t₂ with
  | none => none
  | some (tmpl, st) =>
      some {
        template := tmpl
        params := st.holes.map HoleEntry.param
        leftArgs := leftEnv st.holes
        rightArgs := rightEnv st.holes
        holes := st.holes
      }

/-! ### Invariants & Proofs for Pairwise Anti-Unification -/

/-- Structural state invariant maintained across every step of `antiUnifyAux`. -/
private structure StateInv (maxP : Nat) (base : String) (st : AUState) : Prop where
  bounded : st.holes.length ≤ maxP
  indexed : ∀ i (hi : i < st.holes.length), (st.holes[i]).param = freshParam base i
  closed : ∀ h ∈ st.holes, isClosed h.leftVal ∧ isClosed h.rightVal

private theorem nodup_of_getElem_inj {α : Type} {l : List α}
    (hInj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hx
      rcases List.getElem_of_mem hx with ⟨k, hk, hEq⟩
      have hk1 : k + 1 < (x :: xs).length := Nat.succ_lt_succ hk
      have h0 : (x :: xs)[0] = (x :: xs)[k + 1]'hk1 := hEq.symm
      have hContra := hInj 0 (k + 1) (Nat.zero_lt_succ _) hk1 h0
      omega
    · apply ih
      intro i j hi hj hEq
      have hSuc := hInj (i + 1) (j + 1) (by simp; omega) (by simp; omega) hEq
      omega

private theorem stateInv_empty (maxP : Nat) (base : String) :
    StateInv maxP base { holes := [] } :=
  ⟨Nat.zero_le maxP, (fun _ hi => by simp at hi), (fun _ h => by cases h)⟩

private theorem stateInv_params_nodup {maxP : Nat} {base : String} {st : AUState}
    (hInv : StateInv maxP base st) : (st.holes.map HoleEntry.param).Nodup := by
  apply nodup_of_getElem_inj
  intro i j hi hj hEq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at hEq
  rw [hInv.indexed i hi, hInv.indexed j hj] at hEq
  exact freshParam_injective base hEq

private theorem stateInv_params_not_mem {maxP : Nat} {fresh : String} {avoid : List String}
    {st : AUState} (hInv : StateInv maxP (safePrefix fresh avoid) st) :
    ∀ p ∈ st.holes.map HoleEntry.param, p ∉ avoid := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨h, hMem, rfl⟩
  rcases List.getElem_of_mem hMem with ⟨i, hi, rfl⟩
  rw [hInv.indexed i hi]
  exact freshParam_not_mem_avoid fresh avoid i

private theorem leftEnv_keys (holes : List HoleEntry) :
    (leftEnv holes).map Prod.fst = holes.map HoleEntry.param := by
  simp [leftEnv, List.map_map, Function.comp_def]

private theorem rightEnv_keys (holes : List HoleEntry) :
    (rightEnv holes).map Prod.fst = holes.map HoleEntry.param := by
  simp [rightEnv, List.map_map, Function.comp_def]

private theorem findHole_some_mem {holes : List HoleEntry} {l r : Term} {p : String}
    (h : findHole? holes l r = some p) :
    ∃ entry ∈ holes, entry.param = p ∧ entry.leftVal = l ∧ entry.rightVal = r := by
  induction holes with
  | nil => simp [findHole?] at h
  | cons hd tl ih =>
    simp only [findHole?] at h
    by_cases hCond : (hd.leftVal == l && hd.rightVal == r) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      exact ⟨hd, List.mem_cons_self, h, hCond.1, hCond.2⟩
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨e, he, hp, hl, hr⟩
      exact ⟨e, List.mem_cons_of_mem _ he, hp, hl, hr⟩

/-- Deduplication guarantee: once `(l, r)` is recorded in `st`, `allocHole` reuses its
    existing parameter without allocating a new hole or growing `st.holes`. -/
theorem allocHole_dedup_reuses_param (maxP : Nat) (base : String) (st : AUState)
    (k : HoleKind) (l r : Term) {p : String}
    (hFound : findHole? st.holes l r = some p) :
    allocHole maxP base st k l r = some (p, st) := by
  simp [allocHole, hFound]

private theorem allocHole_spec {maxP : Nat} {base : String} {st st' : AUState}
    {k : HoleKind} {l r : Term} {p : String}
    (hInv : StateInv maxP base st)
    (hClosedL : isClosed l) (hClosedR : isClosed r)
    (hAlloc : allocHole maxP base st k l r = some (p, st')) :
    StateInv maxP base st' ∧
    (∃ extra, st'.holes = st.holes ++ extra) ∧
    (∃ entry ∈ st'.holes, entry.param = p ∧ entry.leftVal = l ∧ entry.rightVal = r) := by
  unfold allocHole at hAlloc
  cases hFind : findHole? st.holes l r with
  | some q =>
    simp only [hFind, Option.some.injEq, Prod.mk.injEq] at hAlloc
    rcases hAlloc with ⟨rfl, rfl⟩
    exact ⟨hInv, ⟨[], by simp⟩, findHole_some_mem hFind⟩
  | none =>
    by_cases hLt : st.holes.length < maxP
    · simp only [hFind, hLt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAlloc
      rcases hAlloc with ⟨rfl, rfl⟩
      let entry : HoleEntry := { param := freshParam base st.holes.length, kind := k, leftVal := l, rightVal := r }
      have hInv' : StateInv maxP base { holes := st.holes ++ [entry] } := by
        refine ⟨?_, ?_, ?_⟩
        · simp; omega
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hIn : i < st.holes.length
          · rw [List.getElem_append_left hIn]
            exact hInv.indexed i hIn
          · have hiEq : i = st.holes.length := by omega
            subst hiEq
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp [entry]
        · intro h hMem
          rcases List.mem_append.mp hMem with hOld | hNew
          · exact hInv.closed h hOld
          · simp only [List.mem_singleton] at hNew
            subst hNew
            exact ⟨hClosedL, hClosedR⟩
      refine ⟨hInv', ⟨[entry], rfl⟩, ⟨entry, ?_, rfl, rfl, rfl⟩⟩
      simp [entry]
    · simp only [hFind, hLt, ↓reduceIte] at hAlloc
      cases hAlloc

private theorem lookupEnv_left_of_mem {maxP : Nat} {base : String} {st : AUState}
    (hInv : StateInv maxP base st) {e : HoleEntry} (hMem : e ∈ st.holes) :
    lookupEnv (leftEnv st.holes) e.param = some e.leftVal := by
  apply lookupEnv_eq_some_of_nodup
  · rw [leftEnv_keys]; exact stateInv_params_nodup hInv
  · exact List.mem_map.mpr ⟨e, hMem, rfl⟩

private theorem lookupEnv_right_of_mem {maxP : Nat} {base : String} {st : AUState}
    (hInv : StateInv maxP base st) {e : HoleEntry} (hMem : e ∈ st.holes) :
    lookupEnv (rightEnv st.holes) e.param = some e.rightVal := by
  apply lookupEnv_eq_some_of_nodup
  · rw [rightEnv_keys]; exact stateInv_params_nodup hInv
  · exact List.mem_map.mpr ⟨e, hMem, rfl⟩

private theorem antiUnifyAux_sound (maxP : Nat) (fresh : String) (avoid : List String) :
    ∀ (t₁ t₂ : Term) (pos : HolePos) (st st' : AUState) (tmpl : Term),
      StateInv maxP (safePrefix fresh avoid) st →
      (∀ v ∈ allVars t₁, v ∈ avoid) →
      (∀ v ∈ allVars t₂, v ∈ avoid) →
      antiUnifyAux maxP (safePrefix fresh avoid) pos st t₁ t₂ = some (tmpl, st') →
      StateInv maxP (safePrefix fresh avoid) st' ∧
      (∃ extra, st'.holes = st.holes ++ extra) ∧
      (∀ v ∈ boundVars tmpl, v ∈ avoid) ∧
      (∀ stFinal,
        StateInv maxP (safePrefix fresh avoid) stFinal →
        (∃ tail, stFinal.holes = st'.holes ++ tail) →
        subst (leftEnv stFinal.holes) tmpl = t₁ ∧
        subst (rightEnv stFinal.holes) tmpl = t₂) := by
  intro t₁
  induction t₁ with
  | var x =>
    intro t₂ pos st st' tmpl hInv hAv1 hAv2 hAux
    unfold antiUnifyAux at hAux
    by_cases hEq : (Term.var x == t₂) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      have htEq : Term.var x = t₂ := beq_iff_eq.mp hEq
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, (fun v hv => by cases hv), ?_⟩
      intro stFinal hInvF _
      have hNotMem : ∀ y ∈ freeVars (.var x), y ∉ (leftEnv stFinal.holes).map Prod.fst := by
        intro y hy
        rw [leftEnv_keys]
        intro hIn
        exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      have hNotMemR : ∀ y ∈ freeVars (.var x), y ∉ (rightEnv stFinal.holes).map Prod.fst := by
        intro y hy
        rw [rightEnv_keys]
        intro hIn
        exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      exact ⟨subst_eq_self_of_disjoint _ _ hNotMem,
             by rw [← htEq]; exact subst_eq_self_of_disjoint _ _ hNotMemR⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCanNone : canAbstractAt pos (.var x) t₂ = none := by
        cases pos <;> simp [canAbstractAt, Term.holeKind?]
      simp [hCanNone] at hAux
  | lit l =>
    intro t₂ pos st st' tmpl hInv hAv1 hAv2 hAux
    unfold antiUnifyAux at hAux
    by_cases hEq : (Term.lit l == t₂) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      have htEq : Term.lit l = t₂ := beq_iff_eq.mp hEq
      rcases hAux with ⟨rfl, rfl⟩
      exact ⟨hInv, ⟨[], by simp⟩, (fun v hv => by cases hv),
             fun _ _ _ => ⟨rfl, htEq⟩⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hAux
      cases hCan : canAbstractAt pos (.lit l) t₂ with
      | none => simp [hCan] at hAux
      | some k =>
        simp only [hCan] at hAux
        cases hAlloc : allocHole maxP (safePrefix fresh avoid) st k (.lit l) t₂ with
        | none => simp [hAlloc] at hAux
        | some res =>
          rcases res with ⟨p, st1⟩
          simp only [hAlloc, Option.some.injEq, Prod.mk.injEq] at hAux
          rcases hAux with ⟨rfl, rfl⟩
          have hCl := canAbstractAt_closed hCan
          rcases allocHole_spec hInv hCl.1 hCl.2.2.1 hAlloc with ⟨hInv', hExt, ⟨e, heMem, rfl, hL, hR⟩⟩
          refine ⟨hInv', hExt, (fun v hv => by cases hv), ?_⟩
          intro stFinal hInvF ⟨tail, hTail⟩
          have heFinal : e ∈ stFinal.holes := hTail ▸ List.mem_append_left tail heMem
          simp only [subst, lookupEnv_left_of_mem hInvF heFinal, lookupEnv_right_of_mem hInvF heFinal]
          exact ⟨hL, hR⟩
  | ty t =>
    intro t₂ pos st st' tmpl hInv hAv1 hAv2 hAux
    unfold antiUnifyAux at hAux
    by_cases hEq : (Term.ty t == t₂) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      have htEq : Term.ty t = t₂ := beq_iff_eq.mp hEq
      rcases hAux with ⟨rfl, rfl⟩
      exact ⟨hInv, ⟨[], by simp⟩, (fun v hv => by cases hv),
             fun _ _ _ => ⟨rfl, htEq⟩⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hAux
      cases hCan : canAbstractAt pos (.ty t) t₂ with
      | none => simp [hCan] at hAux
      | some k =>
        simp only [hCan] at hAux
        cases hAlloc : allocHole maxP (safePrefix fresh avoid) st k (.ty t) t₂ with
        | none => simp [hAlloc] at hAux
        | some res =>
          rcases res with ⟨p, st1⟩
          simp only [hAlloc, Option.some.injEq, Prod.mk.injEq] at hAux
          rcases hAux with ⟨rfl, rfl⟩
          have hCl := canAbstractAt_closed hCan
          rcases allocHole_spec hInv hCl.1 hCl.2.2.1 hAlloc with ⟨hInv', hExt, ⟨e, heMem, rfl, hL, hR⟩⟩
          refine ⟨hInv', hExt, (fun v hv => by cases hv), ?_⟩
          intro stFinal hInvF ⟨tail, hTail⟩
          have heFinal : e ∈ stFinal.holes := hTail ▸ List.mem_append_left tail heMem
          simp only [subst, lookupEnv_left_of_mem hInvF heFinal, lookupEnv_right_of_mem hInvF heFinal]
          exact ⟨hL, hR⟩
  | op o =>
    intro t₂ pos st st' tmpl hInv hAv1 hAv2 hAux
    unfold antiUnifyAux at hAux
    by_cases hEq : (Term.op o == t₂) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      have htEq : Term.op o = t₂ := beq_iff_eq.mp hEq
      rcases hAux with ⟨rfl, rfl⟩
      exact ⟨hInv, ⟨[], by simp⟩, (fun v hv => by cases hv),
             fun _ _ _ => ⟨rfl, htEq⟩⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hAux
      cases hCan : canAbstractAt pos (.op o) t₂ with
      | none => simp [hCan] at hAux
      | some k =>
        simp only [hCan] at hAux
        cases hAlloc : allocHole maxP (safePrefix fresh avoid) st k (.op o) t₂ with
        | none => simp [hAlloc] at hAux
        | some res =>
          rcases res with ⟨p, st1⟩
          simp only [hAlloc, Option.some.injEq, Prod.mk.injEq] at hAux
          rcases hAux with ⟨rfl, rfl⟩
          have hCl := canAbstractAt_closed hCan
          rcases allocHole_spec hInv hCl.1 hCl.2.2.1 hAlloc with ⟨hInv', hExt, ⟨e, heMem, rfl, hL, hR⟩⟩
          refine ⟨hInv', hExt, (fun v hv => by cases hv), ?_⟩
          intro stFinal hInvF ⟨tail, hTail⟩
          have heFinal : e ∈ stFinal.holes := hTail ▸ List.mem_append_left tail heMem
          simp only [subst, lookupEnv_left_of_mem hInvF heFinal, lookupEnv_right_of_mem hInvF heFinal]
          exact ⟨hL, hR⟩
  | binOp op₁ a₁ b₁ ihOp ihA ihB =>
    intro t₂ pos st st' tmpl hInv hAv1 hAv2 hAux
    unfold antiUnifyAux at hAux
    by_cases hEq : (Term.binOp op₁ a₁ b₁ == t₂) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      have htEq : Term.binOp op₁ a₁ b₁ = t₂ := beq_iff_eq.mp hEq
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, (fun v hv => hAv1 v (mem_allVars_of_mem_boundVars hv)), ?_⟩
      intro stFinal hInvF _
      have hNotMem : ∀ y ∈ freeVars (.binOp op₁ a₁ b₁), y ∉ (leftEnv stFinal.holes).map Prod.fst := by
        intro y hy; rw [leftEnv_keys]
        intro hIn; exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      have hNotMemR : ∀ y ∈ freeVars (.binOp op₁ a₁ b₁), y ∉ (rightEnv stFinal.holes).map Prod.fst := by
        intro y hy; rw [rightEnv_keys]
        intro hIn; exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      exact ⟨subst_eq_self_of_disjoint _ _ hNotMem,
             by rw [← htEq]; exact subst_eq_self_of_disjoint _ _ hNotMemR⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCanNone : canAbstractAt pos (.binOp op₁ a₁ b₁) t₂ = none := by
        cases pos <;> simp [canAbstractAt, Term.holeKind?]
      simp only [hCanNone] at hAux
      cases t₂ with
      | binOp op₂ a₂ b₂ =>
        cases hOp : antiUnifyAux maxP (safePrefix fresh avoid) .op st op₁ op₂ with
        | none => simp [hOp] at hAux
        | some rOp =>
          rcases rOp with ⟨tOp, st₁⟩
          simp only [hOp] at hAux
          cases hA : antiUnifyAux maxP (safePrefix fresh avoid) .expr st₁ a₁ a₂ with
          | none => simp [hA] at hAux
          | some rA =>
            rcases rA with ⟨tA, st₂⟩
            simp only [hA] at hAux
            cases hB : antiUnifyAux maxP (safePrefix fresh avoid) .expr st₂ b₁ b₂ with
            | none => simp [hB] at hAux
            | some rB =>
              rcases rB with ⟨tB, st₃⟩
              simp only [hB, Option.some.injEq, Prod.mk.injEq] at hAux
              rcases hAux with ⟨rfl, rfl⟩
              rcases ihOp op₂ .op st st₁ tOp hInv
                (fun v hv => hAv1 v (allVars_binOp_op hv))
                (fun v hv => hAv2 v (allVars_binOp_op hv)) hOp with ⟨hInv₁, ⟨e₁, he₁⟩, hBndOp, hSubOp⟩
              rcases ihA a₂ .expr st₁ st₂ tA hInv₁
                (fun v hv => hAv1 v (allVars_binOp_left hv))
                (fun v hv => hAv2 v (allVars_binOp_left hv)) hA with ⟨hInv₂, ⟨e₂, he₂⟩, hBndA, hSubA⟩
              rcases ihB b₂ .expr st₂ st₃ tB hInv₂
                (fun v hv => hAv1 v (allVars_binOp_right hv))
                (fun v hv => hAv2 v (allVars_binOp_right hv)) hB with ⟨hInv₃, ⟨e₃, he₃⟩, hBndB, hSubB⟩
              refine ⟨hInv₃, ⟨e₁ ++ e₂ ++ e₃, by rw [he₃, he₂, he₁]; simp [List.append_assoc]⟩, ?_, ?_⟩
              · intro v hv
                simp only [boundVars, List.mem_append] at hv
                rcases hv with (hv | hv) | hv
                · exact hBndOp v hv
                · exact hBndA v hv
                · exact hBndB v hv
              · intro stFinal hInvF ⟨tail, hTail⟩
                have hExtOp : ∃ t, stFinal.holes = st₁.holes ++ t :=
                  ⟨e₂ ++ e₃ ++ tail, by rw [hTail, he₃, he₂]; simp [List.append_assoc]⟩
                have hExtA : ∃ t, stFinal.holes = st₂.holes ++ t :=
                  ⟨e₃ ++ tail, by rw [hTail, he₃]; simp [List.append_assoc]⟩
                have hExtB : ∃ t, stFinal.holes = st₃.holes ++ t := ⟨tail, hTail⟩
                rcases hSubOp stFinal hInvF hExtOp with ⟨hOpL, hOpR⟩
                rcases hSubA stFinal hInvF hExtA with ⟨hAL, hAR⟩
                rcases hSubB stFinal hInvF hExtB with ⟨hBL, hBR⟩
                exact ⟨by simp [subst, hOpL, hAL, hBL], by simp [subst, hOpR, hAR, hBR]⟩
      | var _ | lit _ | ty _ | op _ | letIn _ _ _ | lam _ _ => simp at hAux
  | letIn x₁ v₁ b₁ ihV ihB =>
    intro t₂ pos st st' tmpl hInv hAv1 hAv2 hAux
    unfold antiUnifyAux at hAux
    by_cases hEq : (Term.letIn x₁ v₁ b₁ == t₂) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      have htEq : Term.letIn x₁ v₁ b₁ = t₂ := beq_iff_eq.mp hEq
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, (fun v hv => hAv1 v (mem_allVars_of_mem_boundVars hv)), ?_⟩
      intro stFinal hInvF _
      have hNotMem : ∀ y ∈ freeVars (.letIn x₁ v₁ b₁), y ∉ (leftEnv stFinal.holes).map Prod.fst := by
        intro y hy; rw [leftEnv_keys]
        intro hIn; exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      have hNotMemR : ∀ y ∈ freeVars (.letIn x₁ v₁ b₁), y ∉ (rightEnv stFinal.holes).map Prod.fst := by
        intro y hy; rw [rightEnv_keys]
        intro hIn; exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      exact ⟨subst_eq_self_of_disjoint _ _ hNotMem,
             by rw [← htEq]; exact subst_eq_self_of_disjoint _ _ hNotMemR⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCanNone : canAbstractAt pos (.letIn x₁ v₁ b₁) t₂ = none := by
        cases pos <;> simp [canAbstractAt, Term.holeKind?]
      simp only [hCanNone] at hAux
      cases t₂ with
      | letIn x₂ v₂ b₂ =>
        by_cases hxEq : (x₁ == x₂) = true
        · simp only [hxEq, ↓reduceIte] at hAux
          have hx : x₁ = x₂ := beq_iff_eq.mp hxEq
          subst hx
          cases hV : antiUnifyAux maxP (safePrefix fresh avoid) .expr st v₁ v₂ with
          | none => simp [hV] at hAux
          | some rV =>
            rcases rV with ⟨tV, st₁⟩
            simp only [hV] at hAux
            cases hB : antiUnifyAux maxP (safePrefix fresh avoid) .expr st₁ b₁ b₂ with
            | none => simp [hB] at hAux
            | some rB =>
              rcases rB with ⟨tB, st₂⟩
              simp only [hB, Option.some.injEq, Prod.mk.injEq] at hAux
              rcases hAux with ⟨rfl, rfl⟩
              rcases ihV v₂ .expr st st₁ tV hInv
                (fun v hv => hAv1 v (allVars_letIn_val hv))
                (fun v hv => hAv2 v (allVars_letIn_val hv)) hV with ⟨hInv₁, ⟨e₁, he₁⟩, hBndV, hSubV⟩
              rcases ihB b₂ .expr st₁ st₂ tB hInv₁
                (fun v hv => hAv1 v (allVars_letIn_body hv))
                (fun v hv => hAv2 v (allVars_letIn_body hv)) hB with ⟨hInv₂, ⟨e₂, he₂⟩, hBndB, hSubB⟩
              refine ⟨hInv₂, ⟨e₁ ++ e₂, by rw [he₂, he₁]; simp [List.append_assoc]⟩, ?_, ?_⟩
              · intro v hv
                simp only [boundVars, List.mem_cons, List.mem_append] at hv
                rcases hv with rfl | hv | hv
                · exact hAv1 _ (allVars_letIn_binder _ _ _)
                · exact hBndV v hv
                · exact hBndB v hv
              · intro stFinal hInvF ⟨tail, hTail⟩
                have hxAv : x₁ ∈ avoid := hAv1 x₁ (allVars_letIn_binder x₁ v₁ b₁)
                have hxFreshL : x₁ ∉ (leftEnv stFinal.holes).map Prod.fst := by
                  rw [leftEnv_keys]; intro hIn; exact stateInv_params_not_mem hInvF x₁ hIn hxAv
                have hxFreshR : x₁ ∉ (rightEnv stFinal.holes).map Prod.fst := by
                  rw [rightEnv_keys]; intro hIn; exact stateInv_params_not_mem hInvF x₁ hIn hxAv
                have hExtV : ∃ t, stFinal.holes = st₁.holes ++ t :=
                  ⟨e₂ ++ tail, by rw [hTail, he₂]; simp [List.append_assoc]⟩
                have hExtB : ∃ t, stFinal.holes = st₂.holes ++ t := ⟨tail, hTail⟩
                rcases hSubV stFinal hInvF hExtV with ⟨hVL, hVR⟩
                rcases hSubB stFinal hInvF hExtB with ⟨hBL, hBR⟩
                rw [subst, removeKey_eq_self_of_not_mem hxFreshL, hVL, hBL]
                rw [subst, removeKey_eq_self_of_not_mem hxFreshR, hVR, hBR]
                exact ⟨rfl, rfl⟩
        · simp [hxEq] at hAux
      | var _ | lit _ | ty _ | op _ | binOp _ _ _ | lam _ _ => simp at hAux
  | lam x₁ b₁ ihB =>
    intro t₂ pos st st' tmpl hInv hAv1 hAv2 hAux
    unfold antiUnifyAux at hAux
    by_cases hEq : (Term.lam x₁ b₁ == t₂) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      have htEq : Term.lam x₁ b₁ = t₂ := beq_iff_eq.mp hEq
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, (fun v hv => hAv1 v (mem_allVars_of_mem_boundVars hv)), ?_⟩
      intro stFinal hInvF _
      have hNotMem : ∀ y ∈ freeVars (.lam x₁ b₁), y ∉ (leftEnv stFinal.holes).map Prod.fst := by
        intro y hy; rw [leftEnv_keys]
        intro hIn; exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      have hNotMemR : ∀ y ∈ freeVars (.lam x₁ b₁), y ∉ (rightEnv stFinal.holes).map Prod.fst := by
        intro y hy; rw [rightEnv_keys]
        intro hIn; exact stateInv_params_not_mem hInvF y hIn (hAv1 y (mem_allVars_of_mem_freeVars hy))
      exact ⟨subst_eq_self_of_disjoint _ _ hNotMem,
             by rw [← htEq]; exact subst_eq_self_of_disjoint _ _ hNotMemR⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCanNone : canAbstractAt pos (.lam x₁ b₁) t₂ = none := by
        cases pos <;> simp [canAbstractAt, Term.holeKind?]
      simp only [hCanNone] at hAux
      cases t₂ with
      | lam x₂ b₂ =>
        by_cases hxEq : (x₁ == x₂) = true
        · simp only [hxEq, ↓reduceIte] at hAux
          have hx : x₁ = x₂ := beq_iff_eq.mp hxEq
          subst hx
          cases hB : antiUnifyAux maxP (safePrefix fresh avoid) .expr st b₁ b₂ with
          | none => simp [hB] at hAux
          | some rB =>
            rcases rB with ⟨tB, st₁⟩
            simp only [hB, Option.some.injEq, Prod.mk.injEq] at hAux
            rcases hAux with ⟨rfl, rfl⟩
            rcases ihB b₂ .expr st st₁ tB hInv
              (fun v hv => hAv1 v (allVars_lam_body hv))
              (fun v hv => hAv2 v (allVars_lam_body hv)) hB with ⟨hInv₁, hExt, hBndB, hSubB⟩
            refine ⟨hInv₁, hExt, ?_, ?_⟩
            · intro v hv
              simp only [boundVars, List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact hAv1 _ (allVars_lam_binder _ _)
              · exact hBndB v hv
            · intro stFinal hInvF hExtF
              have hxAv : x₁ ∈ avoid := hAv1 x₁ (allVars_lam_binder x₁ b₁)
              have hxFreshL : x₁ ∉ (leftEnv stFinal.holes).map Prod.fst := by
                rw [leftEnv_keys]; intro hIn; exact stateInv_params_not_mem hInvF x₁ hIn hxAv
              have hxFreshR : x₁ ∉ (rightEnv stFinal.holes).map Prod.fst := by
                rw [rightEnv_keys]; intro hIn; exact stateInv_params_not_mem hInvF x₁ hIn hxAv
              rcases hSubB stFinal hInvF hExtF with ⟨hBL, hBR⟩
              rw [subst, removeKey_eq_self_of_not_mem hxFreshL, hBL]
              rw [subst, removeKey_eq_self_of_not_mem hxFreshR, hBR]
              exact ⟨rfl, rfl⟩
        · simp [hxEq] at hAux
      | var _ | lit _ | ty _ | op _ | binOp _ _ _ | letIn _ _ _ => simp at hAux

/-- **Theorem 1 (Left Round-Trip)**: Instantiating the synthesized template with `res.leftArgs`
    reconstructs `t₁` identically. -/
theorem anti_unify_roundtrip_left (maxP : Nat) (fresh : String) (t₁ t₂ : Term)
    (res : AntiUnifyResult)
    (h : antiUnifyPair maxP fresh t₁ t₂ = some res) :
    instantiate res.template res.leftArgs = t₁ := by
  unfold antiUnifyPair at h
  cases hAux : antiUnifyAux maxP (safePrefix fresh (allVars t₁ ++ allVars t₂)) .expr { holes := [] } t₁ t₂ with
  | none => simp [hAux] at h
  | some pair =>
    rcases pair with ⟨tmpl, st⟩
    simp only [hAux, Option.some.injEq] at h
    subst h
    have hSound := antiUnifyAux_sound maxP fresh (allVars t₁ ++ allVars t₂)
      t₁ t₂ .expr { holes := [] } st tmpl
      (stateInv_empty maxP _)
      (fun v hv => List.mem_append_left _ hv)
      (fun v hv => List.mem_append_right _ hv)
      hAux
    exact (hSound.2.2.2 st hSound.1 ⟨[], by simp⟩).1

/-- **Theorem 2 (Right Round-Trip)**: Instantiating the synthesized template with `res.rightArgs`
    reconstructs `t₂` identically. -/
theorem anti_unify_roundtrip_right (maxP : Nat) (fresh : String) (t₁ t₂ : Term)
    (res : AntiUnifyResult)
    (h : antiUnifyPair maxP fresh t₁ t₂ = some res) :
    instantiate res.template res.rightArgs = t₂ := by
  unfold antiUnifyPair at h
  cases hAux : antiUnifyAux maxP (safePrefix fresh (allVars t₁ ++ allVars t₂)) .expr { holes := [] } t₁ t₂ with
  | none => simp [hAux] at h
  | some pair =>
    rcases pair with ⟨tmpl, st⟩
    simp only [hAux, Option.some.injEq] at h
    subst h
    have hSound := antiUnifyAux_sound maxP fresh (allVars t₁ ++ allVars t₂)
      t₁ t₂ .expr { holes := [] } st tmpl
      (stateInv_empty maxP _)
      (fun v hv => List.mem_append_left _ hv)
      (fun v hv => List.mem_append_right _ hv)
      hAux
    exact (hSound.2.2.2 st hSound.1 ⟨[], by simp⟩).2

/-- **Theorem 3 (Bounded Arity)**: The number of synthesized hole parameters never exceeds `maxP`. -/
theorem anti_unify_arity_bounded (maxP : Nat) (fresh : String) (t₁ t₂ : Term)
    (res : AntiUnifyResult)
    (h : antiUnifyPair maxP fresh t₁ t₂ = some res) :
    res.params.length ≤ maxP := by
  unfold antiUnifyPair at h
  cases hAux : antiUnifyAux maxP (safePrefix fresh (allVars t₁ ++ allVars t₂)) .expr { holes := [] } t₁ t₂ with
  | none => simp [hAux] at h
  | some pair =>
    rcases pair with ⟨tmpl, st⟩
    simp only [hAux, Option.some.injEq] at h
    subst h
    have hSound := antiUnifyAux_sound maxP fresh (allVars t₁ ++ allVars t₂)
      t₁ t₂ .expr { holes := [] } st tmpl
      (stateInv_empty maxP _)
      (fun v hv => List.mem_append_left _ hv)
      (fun v hv => List.mem_append_right _ hv)
      hAux
    simp [hSound.1.bounded]

/-- **Theorem 4 (Distinct & Fresh Parameters)**: Synthesized hole parameters are pairwise
    distinct (`List.Nodup`) and disjoint from every free or bound variable in `t₁` and `t₂`. -/
theorem anti_unify_params_distinct (maxP : Nat) (fresh : String) (t₁ t₂ : Term)
    (res : AntiUnifyResult)
    (h : antiUnifyPair maxP fresh t₁ t₂ = some res) :
    res.params.Nodup ∧ (∀ p ∈ res.params, p ∉ allVars t₁ ∧ p ∉ allVars t₂) := by
  unfold antiUnifyPair at h
  cases hAux : antiUnifyAux maxP (safePrefix fresh (allVars t₁ ++ allVars t₂)) .expr { holes := [] } t₁ t₂ with
  | none => simp [hAux] at h
  | some pair =>
    rcases pair with ⟨tmpl, st⟩
    simp only [hAux, Option.some.injEq] at h
    subst h
    have hSound := antiUnifyAux_sound maxP fresh (allVars t₁ ++ allVars t₂)
      t₁ t₂ .expr { holes := [] } st tmpl
      (stateInv_empty maxP _)
      (fun v hv => List.mem_append_left _ hv)
      (fun v hv => List.mem_append_right _ hv)
      hAux
    refine ⟨stateInv_params_nodup hSound.1, ?_⟩
    intro p hp
    have hNotAv := stateInv_params_not_mem hSound.1 p hp
    exact ⟨fun h1 => hNotAv (List.mem_append_left _ h1),
           fun h2 => hNotAv (List.mem_append_right _ h2)⟩

/-- Every argument produced by `antiUnifyPair` is closed, and every binder in `res.template`
    is disjoint from `res.params`. -/
theorem anti_unify_args_closed_and_binders_fresh (maxP : Nat) (fresh : String) (t₁ t₂ : Term)
    (res : AntiUnifyResult)
    (h : antiUnifyPair maxP fresh t₁ t₂ = some res) :
    (∀ kv ∈ res.leftArgs, isClosed kv.2) ∧
    (∀ kv ∈ res.rightArgs, isClosed kv.2) ∧
    (∀ b ∈ boundVars res.template, b ∉ res.leftArgs.map Prod.fst ∧ b ∉ res.rightArgs.map Prod.fst) := by
  unfold antiUnifyPair at h
  cases hAux : antiUnifyAux maxP (safePrefix fresh (allVars t₁ ++ allVars t₂)) .expr { holes := [] } t₁ t₂ with
  | none => simp [hAux] at h
  | some pair =>
    rcases pair with ⟨tmpl, st⟩
    simp only [hAux, Option.some.injEq] at h
    subst h
    have hSound := antiUnifyAux_sound maxP fresh (allVars t₁ ++ allVars t₂)
      t₁ t₂ .expr { holes := [] } st tmpl
      (stateInv_empty maxP _)
      (fun v hv => List.mem_append_left _ hv)
      (fun v hv => List.mem_append_right _ hv)
      hAux
    refine ⟨?_, ?_, ?_⟩
    · intro kv hkv
      rcases List.mem_map.mp hkv with ⟨e, he, rfl⟩
      exact (hSound.1.closed e he).1
    · intro kv hkv
      rcases List.mem_map.mp hkv with ⟨e, he, rfl⟩
      exact (hSound.1.closed e he).2
    · intro b hb
      have hbAv := hSound.2.2.1 b hb
      refine ⟨?_, ?_⟩
      · rw [leftEnv_keys]; intro hIn; exact stateInv_params_not_mem hSound.1 b hIn hbAv
      · rw [rightEnv_keys]; intro hIn; exact stateInv_params_not_mem hSound.1 b hIn hbAv

/-! ### `n`-Way Anti-Unification (`antiUnifyList`) -/

/-- One deduplicated hole across an arbitrary `n`-member clone group. -/
structure MultiHoleEntry where
  param : String
  kind : HoleKind
  values : List Term
  deriving DecidableEq, Repr

/-- Traversal state for `n`-way anti-unification. -/
structure MultiAUState where
  holes : List MultiHoleEntry
  deriving DecidableEq, Repr

/-- Successful `n`-way anti-unification result. -/
structure AntiUnifyListResult where
  template : Term
  params : List String
  memberArgs : List (List (String × Term))
  holes : List MultiHoleEntry
  deriving DecidableEq, Repr

/-- Hole-position guard generalized to a non-empty list `t₀ :: rest`. -/
def canAbstractListAt (pos : HolePos) (t₀ : Term) (rest : List Term) : Option HoleKind :=
  match pos with
  | .binderLhs => none
  | .op =>
      match t₀ with
      | .op _ =>
          if rest.all (fun t => match t with | .op _ => true | _ => false) then
            some .binOp
          else none
      | _ => none
  | .expr =>
      match t₀.holeKind? with
      | some k =>
          if rest.all (fun t => t.holeKind? == some k) then some k else none
      | none => none

private theorem canAbstractListAt_closed {pos : HolePos} {t₀ : Term} {rest : List Term}
    {k : HoleKind} (h : canAbstractListAt pos t₀ rest = some k) :
    ∀ t ∈ (t₀ :: rest), isClosed t ∧ boundVars t = [] := by
  intro t ht
  cases pos with
  | binderLhs => simp [canAbstractListAt] at h
  | op =>
    cases t₀ with
    | op o =>
      simp only [canAbstractListAt] at h
      split at h
      · rename_i hAll
        rcases List.mem_cons.mp ht with rfl | hMem
        · exact ⟨rfl, rfl⟩
        · have hT := List.all_eq_true.mp hAll t hMem
          cases t <;> simp at hT
          exact ⟨rfl, rfl⟩
      · cases h
    | var _ | lit _ | ty _ | binOp _ _ _ | letIn _ _ _ | lam _ _ => simp [canAbstractListAt] at h
  | expr =>
    simp only [canAbstractListAt] at h
    cases hk0 : t₀.holeKind? with
    | none => simp [hk0] at h
    | some k0 =>
      simp only [hk0] at h
      split at h
      · rename_i hAll
        rcases List.mem_cons.mp ht with rfl | hMem
        · exact holeKind_isSome_implies_closed hk0
        · have hT := beq_iff_eq.mp (List.all_eq_true.mp hAll t hMem)
          exact holeKind_isSome_implies_closed hT
      · cases h

/-- Look up an existing `n`-way hole matching the exact member tuple `vals`. -/
def findMultiHole? (holes : List MultiHoleEntry) (vals : List Term) : Option String :=
  match holes with
  | [] => none
  | h :: rest =>
      if h.values == vals then some h.param
      else findMultiHole? rest vals

/-- Reuse an existing `n`-way hole or allocate a fresh parameter under `maxP`. -/
def allocMultiHole (maxP : Nat) (base : String) (st : MultiAUState) (k : HoleKind)
    (vals : List Term) : Option (String × MultiAUState) :=
  match findMultiHole? st.holes vals with
  | some p => some (p, st)
  | none =>
      if st.holes.length < maxP then
        let p := freshParam base st.holes.length
        let entry : MultiHoleEntry := { param := p, kind := k, values := vals }
        some (p, { holes := st.holes ++ [entry] })
      else
        none

/-- Extract `(ops, lefts, rights)` iff every term in `ts` is a `.binOp`. -/
def extractBinOps : List Term → Option (List Term × List Term × List Term)
  | [] => some ([], [], [])
  | .binOp o a b :: rest =>
      match extractBinOps rest with
      | some (os, as, bs) => some (o :: os, a :: as, b :: bs)
      | none => none
  | _ :: _ => none

/-- Extract `(vals, bodies)` iff every term in `ts` is a `.letIn` with identical binder `x`. -/
def extractLetIns (x : String) : List Term → Option (List Term × List Term)
  | [] => some ([], [])
  | .letIn y v b :: rest =>
      if x == y then
        match extractLetIns x rest with
        | some (vs, bs) => some (v :: vs, b :: bs)
        | none => none
      else none
  | _ :: _ => none

/-- Extract `bodies` iff every term in `ts` is a `.lam` with identical binder `x`. -/
def extractLams (x : String) : List Term → Option (List Term)
  | [] => some []
  | .lam y b :: rest =>
      if x == y then
        match extractLams x rest with
        | some bs => some (b :: bs)
        | none => none
      else none
  | _ :: _ => none

/-- Structurally recursive `n`-way anti-unifier on `(t₀ :: rest)`. -/
def antiUnifyListAux (maxP : Nat) (base : String) (pos : HolePos) (st : MultiAUState)
    (t₀ : Term) (rest : List Term) : Option (Term × MultiAUState) :=
  if rest.all (· == t₀) then
    some (t₀, st)
  else
    match canAbstractListAt pos t₀ rest with
    | some k =>
        match allocMultiHole maxP base st k (t₀ :: rest) with
        | some (p, st') => some (.var p, st')
        | none => none
    | none =>
        match t₀ with
        | .binOp op₀ a₀ b₀ =>
            match extractBinOps rest with
            | none => none
            | some (ops, as, bs) =>
                match antiUnifyListAux maxP base .op st op₀ ops with
                | none => none
                | some (tOp, st₁) =>
                    match antiUnifyListAux maxP base .expr st₁ a₀ as with
                    | none => none
                    | some (tA, st₂) =>
                        match antiUnifyListAux maxP base .expr st₂ b₀ bs with
                        | none => none
                        | some (tB, st₃) => some (.binOp tOp tA tB, st₃)
        | .letIn x₀ v₀ b₀ =>
            match extractLetIns x₀ rest with
            | none => none
            | some (vs, bs) =>
                match antiUnifyListAux maxP base .expr st v₀ vs with
                | none => none
                | some (tV, st₁) =>
                    match antiUnifyListAux maxP base .expr st₁ b₀ bs with
                    | none => none
                    | some (tB, st₂) => some (.letIn x₀ tV tB, st₂)
        | .lam x₀ b₀ =>
            match extractLams x₀ rest with
            | none => none
            | some bs =>
                match antiUnifyListAux maxP base .expr st b₀ bs with
                | none => none
                | some (tB, st₁) => some (.lam x₀ tB, st₁)
        | _ => none

/-- Extract the substitution environment for member index `i` from `n`-way hole entries. -/
def memberEnv (holes : List MultiHoleEntry) (i : Nat) : List (String × Term) :=
  holes.map (fun h => (h.param, h.values.getD i (.lit (.nat 0))))

/-- Top-level `n`-way anti-unifier over a non-empty list of terms. -/
def antiUnifyList (maxP : Nat) (fresh : String) (terms : List Term) :
    Option AntiUnifyListResult :=
  match terms with
  | [] => none
  | t₀ :: rest =>
      let avoid := terms.flatMap allVars
      let base := safePrefix fresh avoid
      match antiUnifyListAux maxP base .expr { holes := [] } t₀ rest with
      | none => none
      | some (tmpl, st) =>
          let args := (List.range terms.length).map (memberEnv st.holes)
          some {
            template := tmpl
            params := st.holes.map MultiHoleEntry.param
            memberArgs := args
            holes := st.holes
          }

/-! ### Proofs for `n`-Way Anti-Unification -/

private structure MultiStateInv (maxP arity : Nat) (base : String) (st : MultiAUState) : Prop where
  bounded : st.holes.length ≤ maxP
  indexed : ∀ i (hi : i < st.holes.length), (st.holes[i]).param = freshParam base i
  arityEq : ∀ h ∈ st.holes, h.values.length = arity
  closed : ∀ h ∈ st.holes, ∀ v ∈ h.values, isClosed v

private theorem multiStateInv_empty (maxP arity : Nat) (base : String) :
    MultiStateInv maxP arity base { holes := [] } :=
  ⟨Nat.zero_le maxP, (fun _ hi => by simp at hi), (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem multiStateInv_params_nodup {maxP arity : Nat} {base : String} {st : MultiAUState}
    (hInv : MultiStateInv maxP arity base st) : (st.holes.map MultiHoleEntry.param).Nodup := by
  apply nodup_of_getElem_inj
  intro i j hi hj hEq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at hEq
  rw [hInv.indexed i hi, hInv.indexed j hj] at hEq
  exact freshParam_injective base hEq

private theorem multiStateInv_params_not_mem {maxP arity : Nat} {fresh : String}
    {avoid : List String} {st : MultiAUState}
    (hInv : MultiStateInv maxP arity (safePrefix fresh avoid) st) :
    ∀ p ∈ st.holes.map MultiHoleEntry.param, p ∉ avoid := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨h, hMem, rfl⟩
  rcases List.getElem_of_mem hMem with ⟨i, hi, rfl⟩
  rw [hInv.indexed i hi]
  exact freshParam_not_mem_avoid fresh avoid i

private theorem memberEnv_keys (holes : List MultiHoleEntry) (i : Nat) :
    (memberEnv holes i).map Prod.fst = holes.map MultiHoleEntry.param := by
  simp [memberEnv, List.map_map, Function.comp_def]

private theorem findMultiHole_some_mem {holes : List MultiHoleEntry} {vals : List Term} {p : String}
    (h : findMultiHole? holes vals = some p) :
    ∃ entry ∈ holes, entry.param = p ∧ entry.values = vals := by
  induction holes with
  | nil => simp [findMultiHole?] at h
  | cons hd tl ih =>
    simp only [findMultiHole?] at h
    by_cases hCond : (hd.values == vals) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hd, List.mem_cons_self, h, beq_iff_eq.mp hCond⟩
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨e, he, hp, hv⟩
      exact ⟨e, List.mem_cons_of_mem _ he, hp, hv⟩

private theorem allocMultiHole_spec {maxP arity : Nat} {base : String} {st st' : MultiAUState}
    {k : HoleKind} {vals : List Term} {p : String}
    (hInv : MultiStateInv maxP arity base st)
    (hLen : vals.length = arity)
    (hClosed : ∀ v ∈ vals, isClosed v)
    (hAlloc : allocMultiHole maxP base st k vals = some (p, st')) :
    MultiStateInv maxP arity base st' ∧
    (∃ extra, st'.holes = st.holes ++ extra) ∧
    (∃ entry ∈ st'.holes, entry.param = p ∧ entry.values = vals) := by
  unfold allocMultiHole at hAlloc
  cases hFind : findMultiHole? st.holes vals with
  | some q =>
    simp only [hFind, Option.some.injEq, Prod.mk.injEq] at hAlloc
    rcases hAlloc with ⟨rfl, rfl⟩
    exact ⟨hInv, ⟨[], by simp⟩, findMultiHole_some_mem hFind⟩
  | none =>
    by_cases hLt : st.holes.length < maxP
    · simp only [hFind, hLt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAlloc
      rcases hAlloc with ⟨rfl, rfl⟩
      let entry : MultiHoleEntry := { param := freshParam base st.holes.length, kind := k, values := vals }
      have hInv' : MultiStateInv maxP arity base { holes := st.holes ++ [entry] } := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp; omega
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hIn : i < st.holes.length
          · rw [List.getElem_append_left hIn]; exact hInv.indexed i hIn
          · have hiEq : i = st.holes.length := by omega
            subst hiEq
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp [entry]
        · intro h hMem
          rcases List.mem_append.mp hMem with hOld | hNew
          · exact hInv.arityEq h hOld
          · simp only [List.mem_singleton] at hNew; subst hNew; exact hLen
        · intro h hMem
          rcases List.mem_append.mp hMem with hOld | hNew
          · exact hInv.closed h hOld
          · simp only [List.mem_singleton] at hNew; subst hNew; exact hClosed
      refine ⟨hInv', ⟨[entry], rfl⟩, ⟨entry, ?_, rfl, rfl⟩⟩
      simp [entry]
    · simp only [hFind, hLt, ↓reduceIte] at hAlloc
      cases hAlloc

private theorem extractBinOps_spec {rest : List Term} {ops as bs : List Term}
    (h : extractBinOps rest = some (ops, as, bs)) :
    ∃ (ho : ops.length = rest.length) (ha : as.length = rest.length) (hb : bs.length = rest.length),
      ∀ i (hi : i < rest.length),
        rest[i] = .binOp (ops[i]'(ho.symm ▸ hi)) (as[i]'(ha.symm ▸ hi)) (bs[i]'(hb.symm ▸ hi)) := by
  induction rest generalizing ops as bs with
  | nil =>
    simp only [extractBinOps, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, fun _ hi => by simp at hi⟩
  | cons hd tl ih =>
    cases hd with
    | binOp o a b =>
      simp only [extractBinOps] at h
      cases hRec : extractBinOps tl with
      | none => simp [hRec] at h
      | some triple =>
        rcases triple with ⟨os, as', bs'⟩
        simp only [hRec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rcases ih hRec with ⟨ho, ha, hb, hAt⟩
        refine ⟨by simp [ho], by simp [ha], by simp [hb], ?_⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ k =>
          simp only [List.getElem_cons_succ]
          exact hAt k (by simp at hi; omega)
    | var _ | lit _ | ty _ | op _ | letIn _ _ _ | lam _ _ => simp [extractBinOps] at h

private theorem extractLetIns_spec {x : String} {rest : List Term} {vs bs : List Term}
    (h : extractLetIns x rest = some (vs, bs)) :
    ∃ (hv : vs.length = rest.length) (hb : bs.length = rest.length),
      ∀ i (hi : i < rest.length),
        rest[i] = .letIn x (vs[i]'(hv.symm ▸ hi)) (bs[i]'(hb.symm ▸ hi)) := by
  induction rest generalizing vs bs with
  | nil =>
    simp only [extractLetIns, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun _ hi => by simp at hi⟩
  | cons hd tl ih =>
    cases hd with
    | letIn y v b =>
      simp only [extractLetIns] at h
      by_cases hxy : (x == y) = true
      · simp only [hxy, ↓reduceIte] at h
        have hEq : x = y := beq_iff_eq.mp hxy
        subst hEq
        cases hRec : extractLetIns x tl with
        | none => simp [hRec] at h
        | some pair =>
          rcases pair with ⟨vs', bs'⟩
          simp only [hRec, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih hRec with ⟨hv, hb, hAt⟩
          refine ⟨by simp [hv], by simp [hb], ?_⟩
          intro i hi
          cases i with
          | zero => rfl
          | succ k =>
            simp only [List.getElem_cons_succ]
            exact hAt k (by simp at hi; omega)
      · simp [hxy] at h
    | var _ | lit _ | ty _ | op _ | binOp _ _ _ | lam _ _ => simp [extractLetIns] at h

private theorem extractLams_spec {x : String} {rest : List Term} {bs : List Term}
    (h : extractLams x rest = some bs) :
    ∃ (hb : bs.length = rest.length),
      ∀ i (hi : i < rest.length), rest[i] = .lam x (bs[i]'(hb.symm ▸ hi)) := by
  induction rest generalizing bs with
  | nil =>
    simp only [extractLams, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi => by simp at hi⟩
  | cons hd tl ih =>
    cases hd with
    | lam y b =>
      simp only [extractLams] at h
      by_cases hxy : (x == y) = true
      · simp only [hxy, ↓reduceIte] at h
        have hEq : x = y := beq_iff_eq.mp hxy
        subst hEq
        cases hRec : extractLams x tl with
        | none => simp [hRec] at h
        | some bs' =>
          simp only [hRec, Option.some.injEq] at h
          subst h
          rcases ih hRec with ⟨hb, hAt⟩
          refine ⟨by simp [hb], ?_⟩
          intro i hi
          cases i with
          | zero => rfl
          | succ k =>
            simp only [List.getElem_cons_succ]
            exact hAt k (by simp at hi; omega)
      · simp [hxy] at h
    | var _ | lit _ | ty _ | op _ | binOp _ _ _ | letIn _ _ _ => simp [extractLams] at h

private theorem lookupEnv_member_of_mem {maxP arity : Nat} {base : String} {st : MultiAUState}
    (hInv : MultiStateInv maxP arity base st) {e : MultiHoleEntry} (hMem : e ∈ st.holes)
    {i : Nat} (hi : i < arity) :
    lookupEnv (memberEnv st.holes i) e.param = some (e.values[i]'(by rw [hInv.arityEq e hMem]; exact hi)) := by
  have hLen : i < e.values.length := by rw [hInv.arityEq e hMem]; exact hi
  have hGetD : e.values.getD i (.lit (.nat 0)) = e.values[i]'hLen := by
    simp [List.getD, hLen]
  rw [← hGetD]
  apply lookupEnv_eq_some_of_nodup
  · rw [memberEnv_keys]; exact multiStateInv_params_nodup hInv
  · exact List.mem_map.mpr ⟨e, hMem, rfl⟩

private theorem antiUnifyListAux_sound (maxP : Nat) (fresh : String) (avoid : List String) :
    ∀ (t₀ : Term) (rest : List Term) (pos : HolePos) (st st' : MultiAUState) (tmpl : Term),
      MultiStateInv maxP (rest.length + 1) (safePrefix fresh avoid) st →
      (∀ t ∈ (t₀ :: rest), ∀ v ∈ allVars t, v ∈ avoid) →
      antiUnifyListAux maxP (safePrefix fresh avoid) pos st t₀ rest = some (tmpl, st') →
      MultiStateInv maxP (rest.length + 1) (safePrefix fresh avoid) st' ∧
      (∃ extra, st'.holes = st.holes ++ extra) ∧
      (∀ stFinal,
        MultiStateInv maxP (rest.length + 1) (safePrefix fresh avoid) stFinal →
        (∃ tail, stFinal.holes = st'.holes ++ tail) →
        ∀ i (hi : i < (t₀ :: rest).length),
          subst (memberEnv stFinal.holes i) tmpl = (t₀ :: rest)[i]) := by
  intro t₀
  induction t₀ with
  | var x =>
    intro rest pos st st' tmpl hInv hAv hAux
    unfold antiUnifyListAux at hAux
    by_cases hAll : rest.all (· == Term.var x) = true
    · simp only [hAll, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, ?_⟩
      intro stFinal hInvF _ i hi
      have hNotMem : ∀ y ∈ freeVars (.var x), y ∉ (memberEnv stFinal.holes i).map Prod.fst := by
        intro y hy; rw [memberEnv_keys]
        intro hIn
        exact multiStateInv_params_not_mem hInvF y hIn (hAv _ List.mem_cons_self y (mem_allVars_of_mem_freeVars hy))
      rw [subst_eq_self_of_disjoint _ _ hNotMem]
      cases i with
      | zero => rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        have hk : k < rest.length := by simp at hi; omega
        exact (beq_iff_eq.mp (List.all_eq_true.mp hAll rest[k] (List.getElem_mem hk))).symm
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCan : canAbstractListAt pos (.var x) rest = none := by
        cases pos <;> simp [canAbstractListAt, Term.holeKind?]
      simp [hCan] at hAux
  | lit l =>
    intro rest pos st st' tmpl hInv hAv hAux
    unfold antiUnifyListAux at hAux
    by_cases hAll : rest.all (· == Term.lit l) = true
    · simp only [hAll, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, ?_⟩
      intro _ _ _ i hi
      simp only [subst]
      cases i with
      | zero => rfl
      | succ k =>
        have hk : k < rest.length := by simp at hi; omega
        exact (beq_iff_eq.mp (List.all_eq_true.mp hAll rest[k] (List.getElem_mem hk))).symm
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hAux
      cases hCan : canAbstractListAt pos (.lit l) rest with
      | none => simp [hCan] at hAux
      | some k =>
        simp only [hCan] at hAux
        cases hAlloc : allocMultiHole maxP (safePrefix fresh avoid) st k (.lit l :: rest) with
        | none => simp [hAlloc] at hAux
        | some res =>
          rcases res with ⟨p, st1⟩
          simp only [hAlloc, Option.some.injEq, Prod.mk.injEq] at hAux
          rcases hAux with ⟨rfl, rfl⟩
          have hCl : ∀ v ∈ (.lit l :: rest), isClosed v := fun v hv => (canAbstractListAt_closed hCan v hv).1
          rcases allocMultiHole_spec hInv (by simp) hCl hAlloc with ⟨hInv', hExt, ⟨e, heMem, rfl, hVals⟩⟩
          refine ⟨hInv', hExt, ?_⟩
          intro stFinal hInvF ⟨tail, hTail⟩ i hi
          have heFinal : e ∈ stFinal.holes := hTail ▸ List.mem_append_left tail heMem
          have hiArity : i < rest.length + 1 := by simp at hi; omega
          simp only [subst, lookupEnv_member_of_mem hInvF heFinal hiArity]
          simp [hVals]
  | ty t =>
    intro rest pos st st' tmpl hInv hAv hAux
    unfold antiUnifyListAux at hAux
    by_cases hAll : rest.all (· == Term.ty t) = true
    · simp only [hAll, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, ?_⟩
      intro _ _ _ i hi
      simp only [subst]
      cases i with
      | zero => rfl
      | succ k =>
        have hk : k < rest.length := by simp at hi; omega
        exact (beq_iff_eq.mp (List.all_eq_true.mp hAll rest[k] (List.getElem_mem hk))).symm
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hAux
      cases hCan : canAbstractListAt pos (.ty t) rest with
      | none => simp [hCan] at hAux
      | some k =>
        simp only [hCan] at hAux
        cases hAlloc : allocMultiHole maxP (safePrefix fresh avoid) st k (.ty t :: rest) with
        | none => simp [hAlloc] at hAux
        | some res =>
          rcases res with ⟨p, st1⟩
          simp only [hAlloc, Option.some.injEq, Prod.mk.injEq] at hAux
          rcases hAux with ⟨rfl, rfl⟩
          have hCl : ∀ v ∈ (.ty t :: rest), isClosed v := fun v hv => (canAbstractListAt_closed hCan v hv).1
          rcases allocMultiHole_spec hInv (by simp) hCl hAlloc with ⟨hInv', hExt, ⟨e, heMem, rfl, hVals⟩⟩
          refine ⟨hInv', hExt, ?_⟩
          intro stFinal hInvF ⟨tail, hTail⟩ i hi
          have heFinal : e ∈ stFinal.holes := hTail ▸ List.mem_append_left tail heMem
          have hiArity : i < rest.length + 1 := by simp at hi; omega
          simp only [subst, lookupEnv_member_of_mem hInvF heFinal hiArity]
          simp [hVals]
  | op o =>
    intro rest pos st st' tmpl hInv hAv hAux
    unfold antiUnifyListAux at hAux
    by_cases hAll : rest.all (· == Term.op o) = true
    · simp only [hAll, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, ?_⟩
      intro _ _ _ i hi
      simp only [subst]
      cases i with
      | zero => rfl
      | succ k =>
        have hk : k < rest.length := by simp at hi; omega
        exact (beq_iff_eq.mp (List.all_eq_true.mp hAll rest[k] (List.getElem_mem hk))).symm
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hAux
      cases hCan : canAbstractListAt pos (.op o) rest with
      | none => simp [hCan] at hAux
      | some k =>
        simp only [hCan] at hAux
        cases hAlloc : allocMultiHole maxP (safePrefix fresh avoid) st k (.op o :: rest) with
        | none => simp [hAlloc] at hAux
        | some res =>
          rcases res with ⟨p, st1⟩
          simp only [hAlloc, Option.some.injEq, Prod.mk.injEq] at hAux
          rcases hAux with ⟨rfl, rfl⟩
          have hCl : ∀ v ∈ (.op o :: rest), isClosed v := fun v hv => (canAbstractListAt_closed hCan v hv).1
          rcases allocMultiHole_spec hInv (by simp) hCl hAlloc with ⟨hInv', hExt, ⟨e, heMem, rfl, hVals⟩⟩
          refine ⟨hInv', hExt, ?_⟩
          intro stFinal hInvF ⟨tail, hTail⟩ i hi
          have heFinal : e ∈ stFinal.holes := hTail ▸ List.mem_append_left tail heMem
          have hiArity : i < rest.length + 1 := by simp at hi; omega
          simp only [subst, lookupEnv_member_of_mem hInvF heFinal hiArity]
          simp [hVals]
  | binOp op₀ a₀ b₀ ihOp ihA ihB =>
    intro rest pos st st' tmpl hInv hAv hAux
    unfold antiUnifyListAux at hAux
    by_cases hAll : rest.all (· == Term.binOp op₀ a₀ b₀) = true
    · simp only [hAll, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, ?_⟩
      intro stFinal hInvF _ i hi
      have hNotMem : ∀ y ∈ freeVars (.binOp op₀ a₀ b₀), y ∉ (memberEnv stFinal.holes i).map Prod.fst := by
        intro y hy; rw [memberEnv_keys]
        intro hIn
        exact multiStateInv_params_not_mem hInvF y hIn (hAv _ List.mem_cons_self y (mem_allVars_of_mem_freeVars hy))
      rw [subst_eq_self_of_disjoint _ _ hNotMem]
      cases i with
      | zero => rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        have hk : k < rest.length := by simp at hi; omega
        exact (beq_iff_eq.mp (List.all_eq_true.mp hAll rest[k] (List.getElem_mem hk))).symm
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCan : canAbstractListAt pos (.binOp op₀ a₀ b₀) rest = none := by
        cases pos <;> simp [canAbstractListAt, Term.holeKind?]
      simp only [hCan] at hAux
      cases hExtB : extractBinOps rest with
      | none => simp [hExtB] at hAux
      | some triple =>
        rcases triple with ⟨ops, as, bs⟩
        simp only [hExtB] at hAux
        rcases extractBinOps_spec hExtB with ⟨hLenO, hLenA, hLenB, hAt⟩
        cases hOp : antiUnifyListAux maxP (safePrefix fresh avoid) .op st op₀ ops with
        | none => simp [hOp] at hAux
        | some rOp =>
          rcases rOp with ⟨tOp, st₁⟩
          simp only [hOp] at hAux
          cases hA : antiUnifyListAux maxP (safePrefix fresh avoid) .expr st₁ a₀ as with
          | none => simp [hA] at hAux
          | some rA =>
            rcases rA with ⟨tA, st₂⟩
            simp only [hA] at hAux
            cases hB : antiUnifyListAux maxP (safePrefix fresh avoid) .expr st₂ b₀ bs with
            | none => simp [hB] at hAux
            | some rB =>
              rcases rB with ⟨tB, st₃⟩
              simp only [hB, Option.some.injEq, Prod.mk.injEq] at hAux
              rcases hAux with ⟨rfl, rfl⟩
              have hAvOp : ∀ t ∈ (op₀ :: ops), ∀ v ∈ allVars t, v ∈ avoid := by
                intro t ht v hv
                rcases List.mem_cons.mp ht with rfl | hMem
                · exact hAv _ List.mem_cons_self v (allVars_binOp_op hv)
                · rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
                  have hkR : k < rest.length := by omega
                  have hElem := hAt k hkR
                  have hMemR : rest[k] ∈ (.binOp op₀ a₀ b₀ :: rest) :=
                    List.mem_cons_of_mem _ (List.getElem_mem hkR)
                  exact hAv _ hMemR v (hElem ▸ allVars_binOp_op hv)
              have hAvA : ∀ t ∈ (a₀ :: as), ∀ v ∈ allVars t, v ∈ avoid := by
                intro t ht v hv
                rcases List.mem_cons.mp ht with rfl | hMem
                · exact hAv _ List.mem_cons_self v (allVars_binOp_left hv)
                · rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
                  have hkR : k < rest.length := by omega
                  have hElem := hAt k hkR
                  have hMemR : rest[k] ∈ (.binOp op₀ a₀ b₀ :: rest) :=
                    List.mem_cons_of_mem _ (List.getElem_mem hkR)
                  exact hAv _ hMemR v (hElem ▸ allVars_binOp_left hv)
              have hAvB : ∀ t ∈ (b₀ :: bs), ∀ v ∈ allVars t, v ∈ avoid := by
                intro t ht v hv
                rcases List.mem_cons.mp ht with rfl | hMem
                · exact hAv _ List.mem_cons_self v (allVars_binOp_right hv)
                · rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
                  have hkR : k < rest.length := by omega
                  have hElem := hAt k hkR
                  have hMemR : rest[k] ∈ (.binOp op₀ a₀ b₀ :: rest) :=
                    List.mem_cons_of_mem _ (List.getElem_mem hkR)
                  exact hAv _ hMemR v (hElem ▸ allVars_binOp_right hv)
              rcases ihOp ops .op st st₁ tOp (hLenO.symm ▸ hInv) hAvOp hOp with ⟨hInv₁, ⟨e₁, he₁⟩, hSubOp⟩
              rcases ihA as .expr st₁ st₂ tA (hLenA.symm ▸ hLenO ▸ hInv₁) hAvA hA with ⟨hInv₂, ⟨e₂, he₂⟩, hSubA⟩
              rcases ihB bs .expr st₂ st₃ tB (hLenB.symm ▸ hLenA ▸ hInv₂) hAvB hB with ⟨hInv₃, ⟨e₃, he₃⟩, hSubB⟩
              refine ⟨hLenB ▸ hInv₃, ⟨e₁ ++ e₂ ++ e₃, by rw [he₃, he₂, he₁]; simp [List.append_assoc]⟩, ?_⟩
              intro stFinal hInvF ⟨tail, hTail⟩ i hi
              have hExtOp : ∃ t, stFinal.holes = st₁.holes ++ t :=
                ⟨e₂ ++ e₃ ++ tail, by rw [hTail, he₃, he₂]; simp [List.append_assoc]⟩
              have hExtA : ∃ t, stFinal.holes = st₂.holes ++ t :=
                ⟨e₃ ++ tail, by rw [hTail, he₃]; simp [List.append_assoc]⟩
              have hExtB : ∃ t, stFinal.holes = st₃.holes ++ t := ⟨tail, hTail⟩
              have hSO := hSubOp stFinal (hLenO.symm ▸ hInvF) hExtOp i (by simp at hi ⊢; omega)
              have hSA := hSubA stFinal (hLenA.symm ▸ hInvF) hExtA i (by simp at hi ⊢; omega)
              have hSB := hSubB stFinal (hLenB.symm ▸ hInvF) hExtB i (by simp at hi ⊢; omega)
              simp only [subst, hSO, hSA, hSB]
              cases i with
              | zero => rfl
              | succ k =>
                simp only [List.getElem_cons_succ]
                exact (hAt k (by simp at hi; omega)).symm
  | letIn x₀ v₀ b₀ ihV ihB =>
    intro rest pos st st' tmpl hInv hAv hAux
    unfold antiUnifyListAux at hAux
    by_cases hAll : rest.all (· == Term.letIn x₀ v₀ b₀) = true
    · simp only [hAll, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, ?_⟩
      intro stFinal hInvF _ i hi
      have hNotMem : ∀ y ∈ freeVars (.letIn x₀ v₀ b₀), y ∉ (memberEnv stFinal.holes i).map Prod.fst := by
        intro y hy; rw [memberEnv_keys]
        intro hIn
        exact multiStateInv_params_not_mem hInvF y hIn (hAv _ List.mem_cons_self y (mem_allVars_of_mem_freeVars hy))
      rw [subst_eq_self_of_disjoint _ _ hNotMem]
      cases i with
      | zero => rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        have hk : k < rest.length := by simp at hi; omega
        exact (beq_iff_eq.mp (List.all_eq_true.mp hAll rest[k] (List.getElem_mem hk))).symm
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCan : canAbstractListAt pos (.letIn x₀ v₀ b₀) rest = none := by
        cases pos <;> simp [canAbstractListAt, Term.holeKind?]
      simp only [hCan] at hAux
      cases hExtL : extractLetIns x₀ rest with
      | none => simp [hExtL] at hAux
      | some pair =>
        rcases pair with ⟨vs, bs⟩
        simp only [hExtL] at hAux
        rcases extractLetIns_spec hExtL with ⟨hLenV, hLenB, hAt⟩
        cases hV : antiUnifyListAux maxP (safePrefix fresh avoid) .expr st v₀ vs with
        | none => simp [hV] at hAux
        | some rV =>
          rcases rV with ⟨tV, st₁⟩
          simp only [hV] at hAux
          cases hB : antiUnifyListAux maxP (safePrefix fresh avoid) .expr st₁ b₀ bs with
          | none => simp [hB] at hAux
          | some rB =>
            rcases rB with ⟨tB, st₂⟩
            simp only [hB, Option.some.injEq, Prod.mk.injEq] at hAux
            rcases hAux with ⟨rfl, rfl⟩
            have hAvV : ∀ t ∈ (v₀ :: vs), ∀ v ∈ allVars t, v ∈ avoid := by
              intro t ht v hv
              rcases List.mem_cons.mp ht with rfl | hMem
              · exact hAv _ List.mem_cons_self v (allVars_letIn_val hv)
              · rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
                have hkR : k < rest.length := by omega
                have hElem := hAt k hkR
                have hMemR : rest[k] ∈ (.letIn x₀ v₀ b₀ :: rest) :=
                  List.mem_cons_of_mem _ (List.getElem_mem hkR)
                exact hAv _ hMemR v (hElem ▸ allVars_letIn_val hv)
            have hAvB : ∀ t ∈ (b₀ :: bs), ∀ v ∈ allVars t, v ∈ avoid := by
              intro t ht v hv
              rcases List.mem_cons.mp ht with rfl | hMem
              · exact hAv _ List.mem_cons_self v (allVars_letIn_body hv)
              · rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
                have hkR : k < rest.length := by omega
                have hElem := hAt k hkR
                have hMemR : rest[k] ∈ (.letIn x₀ v₀ b₀ :: rest) :=
                  List.mem_cons_of_mem _ (List.getElem_mem hkR)
                exact hAv _ hMemR v (hElem ▸ allVars_letIn_body hv)
            rcases ihV vs .expr st st₁ tV (hLenV.symm ▸ hInv) hAvV hV with ⟨hInv₁, ⟨e₁, he₁⟩, hSubV⟩
            rcases ihB bs .expr st₁ st₂ tB (hLenB.symm ▸ hLenV ▸ hInv₁) hAvB hB with ⟨hInv₂, ⟨e₂, he₂⟩, hSubB⟩
            refine ⟨hLenB ▸ hInv₂, ⟨e₁ ++ e₂, by rw [he₂, he₁]; simp [List.append_assoc]⟩, ?_⟩
            intro stFinal hInvF ⟨tail, hTail⟩ i hi
            have hxAv : x₀ ∈ avoid := hAv _ List.mem_cons_self x₀ (allVars_letIn_binder x₀ v₀ b₀)
            have hxFresh : x₀ ∉ (memberEnv stFinal.holes i).map Prod.fst := by
              rw [memberEnv_keys]; intro hIn; exact multiStateInv_params_not_mem hInvF x₀ hIn hxAv
            have hExtV : ∃ t, stFinal.holes = st₁.holes ++ t :=
              ⟨e₂ ++ tail, by rw [hTail, he₂]; simp [List.append_assoc]⟩
            have hExtB : ∃ t, stFinal.holes = st₂.holes ++ t := ⟨tail, hTail⟩
            have hSV := hSubV stFinal (hLenV.symm ▸ hInvF) hExtV i (by simp at hi ⊢; omega)
            have hSB := hSubB stFinal (hLenB.symm ▸ hInvF) hExtB i (by simp at hi ⊢; omega)
            rw [subst, removeKey_eq_self_of_not_mem hxFresh, hSV, hSB]
            cases i with
            | zero => rfl
            | succ k =>
              simp only [List.getElem_cons_succ]
              exact (hAt k (by simp at hi; omega)).symm
  | lam x₀ b₀ ihB =>
    intro rest pos st st' tmpl hInv hAv hAux
    unfold antiUnifyListAux at hAux
    by_cases hAll : rest.all (· == Term.lam x₀ b₀) = true
    · simp only [hAll, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAux
      rcases hAux with ⟨rfl, rfl⟩
      refine ⟨hInv, ⟨[], by simp⟩, ?_⟩
      intro stFinal hInvF _ i hi
      have hNotMem : ∀ y ∈ freeVars (.lam x₀ b₀), y ∉ (memberEnv stFinal.holes i).map Prod.fst := by
        intro y hy; rw [memberEnv_keys]
        intro hIn
        exact multiStateInv_params_not_mem hInvF y hIn (hAv _ List.mem_cons_self y (mem_allVars_of_mem_freeVars hy))
      rw [subst_eq_self_of_disjoint _ _ hNotMem]
      cases i with
      | zero => rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        have hk : k < rest.length := by simp at hi; omega
        exact (beq_iff_eq.mp (List.all_eq_true.mp hAll rest[k] (List.getElem_mem hk))).symm
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hAux
      have hCan : canAbstractListAt pos (.lam x₀ b₀) rest = none := by
        cases pos <;> simp [canAbstractListAt, Term.holeKind?]
      simp only [hCan] at hAux
      cases hExtL : extractLams x₀ rest with
      | none => simp [hExtL] at hAux
      | some bs =>
        simp only [hExtL] at hAux
        rcases extractLams_spec hExtL with ⟨hLenB, hAt⟩
        cases hB : antiUnifyListAux maxP (safePrefix fresh avoid) .expr st b₀ bs with
        | none => simp [hB] at hAux
        | some rB =>
          rcases rB with ⟨tB, st₁⟩
          simp only [hB, Option.some.injEq, Prod.mk.injEq] at hAux
          rcases hAux with ⟨rfl, rfl⟩
          have hAvB : ∀ t ∈ (b₀ :: bs), ∀ v ∈ allVars t, v ∈ avoid := by
            intro t ht v hv
            rcases List.mem_cons.mp ht with rfl | hMem
            · exact hAv _ List.mem_cons_self v (allVars_lam_body hv)
            · rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
              have hkR : k < rest.length := by omega
              have hElem := hAt k hkR
              have hMemR : rest[k] ∈ (.lam x₀ b₀ :: rest) :=
                List.mem_cons_of_mem _ (List.getElem_mem hkR)
              exact hAv _ hMemR v (hElem ▸ allVars_lam_body hv)
          rcases ihB bs .expr st st₁ tB (hLenB.symm ▸ hInv) hAvB hB with ⟨hInv₁, hExt, hSubB⟩
          refine ⟨hLenB ▸ hInv₁, hExt, ?_⟩
          intro stFinal hInvF hExtF i hi
          have hxAv : x₀ ∈ avoid := hAv _ List.mem_cons_self x₀ (allVars_lam_binder x₀ b₀)
          have hxFresh : x₀ ∉ (memberEnv stFinal.holes i).map Prod.fst := by
            rw [memberEnv_keys]; intro hIn; exact multiStateInv_params_not_mem hInvF x₀ hIn hxAv
          have hSB := hSubB stFinal (hLenB.symm ▸ hInvF) hExtF i (by simp at hi ⊢; omega)
          rw [subst, removeKey_eq_self_of_not_mem hxFresh, hSB]
          cases i with
          | zero => rfl
          | succ k =>
            simp only [List.getElem_cons_succ]
            exact (hAt k (by simp at hi; omega)).symm

/-- **`n`-Way Anti-Unification Round-Trip**: For every member `i < terms.length`,
    instantiating `res.template` with `res.memberArgs[i]` recovers `terms[i]` identically. -/
theorem anti_unify_list_roundtrip (maxP : Nat) (fresh : String) (terms : List Term)
    (res : AntiUnifyListResult)
    (h : antiUnifyList maxP fresh terms = some res) :
    ∃ hLen : res.memberArgs.length = terms.length,
      ∀ i (hi : i < terms.length),
        instantiate res.template (res.memberArgs[i]'(hLen ▸ hi)) = terms[i] := by
  cases terms with
  | nil => simp [antiUnifyList] at h
  | cons t₀ rest =>
    dsimp only [antiUnifyList] at h
    cases hAux : antiUnifyListAux maxP (safePrefix fresh ((t₀ :: rest).flatMap allVars)) .expr { holes := [] } t₀ rest with
    | none => rw [hAux] at h; cases h
    | some pair =>
      rcases pair with ⟨tmpl, st⟩
      rw [hAux] at h
      simp only [Option.some.injEq] at h
      subst h
      have hSound := antiUnifyListAux_sound maxP fresh ((t₀ :: rest).flatMap allVars)
        t₀ rest .expr { holes := [] } st tmpl
        (multiStateInv_empty maxP _ _)
        (fun t ht v hv => List.mem_flatMap.mpr ⟨t, ht, hv⟩)
        hAux
      refine ⟨by simp, ?_⟩
      intro i hi
      simp only [instantiate, List.getElem_map, List.getElem_range]
      exact hSound.2.2 st hSound.1 ⟨[], by simp⟩ i hi

/-- **`n`-Way Arity Bound**: `res.params.length ≤ maxP`. -/
theorem anti_unify_list_arity_bounded (maxP : Nat) (fresh : String) (terms : List Term)
    (res : AntiUnifyListResult)
    (h : antiUnifyList maxP fresh terms = some res) :
    res.params.length ≤ maxP := by
  cases terms with
  | nil => simp [antiUnifyList] at h
  | cons t₀ rest =>
    dsimp only [antiUnifyList] at h
    cases hAux : antiUnifyListAux maxP (safePrefix fresh ((t₀ :: rest).flatMap allVars)) .expr { holes := [] } t₀ rest with
    | none => rw [hAux] at h; cases h
    | some pair =>
      rcases pair with ⟨tmpl, st⟩
      rw [hAux] at h
      simp only [Option.some.injEq] at h
      subst h
      have hSound := antiUnifyListAux_sound maxP fresh ((t₀ :: rest).flatMap allVars)
        t₀ rest .expr { holes := [] } st tmpl
        (multiStateInv_empty maxP _ _)
        (fun t ht v hv => List.mem_flatMap.mpr ⟨t, ht, hv⟩)
        hAux
      simp [hSound.1.bounded]

/-- **`n`-Way Distinct & Fresh Parameters**: `res.params.Nodup` and disjoint from every
    member's variables. -/
theorem anti_unify_list_params_distinct (maxP : Nat) (fresh : String) (terms : List Term)
    (res : AntiUnifyListResult)
    (h : antiUnifyList maxP fresh terms = some res) :
    res.params.Nodup ∧ (∀ p ∈ res.params, ∀ t ∈ terms, p ∉ allVars t) := by
  cases terms with
  | nil => simp [antiUnifyList] at h
  | cons t₀ rest =>
    dsimp only [antiUnifyList] at h
    cases hAux : antiUnifyListAux maxP (safePrefix fresh ((t₀ :: rest).flatMap allVars)) .expr { holes := [] } t₀ rest with
    | none => rw [hAux] at h; cases h
    | some pair =>
      rcases pair with ⟨tmpl, st⟩
      rw [hAux] at h
      simp only [Option.some.injEq] at h
      subst h
      have hSound := antiUnifyListAux_sound maxP fresh ((t₀ :: rest).flatMap allVars)
        t₀ rest .expr { holes := [] } st tmpl
        (multiStateInv_empty maxP _ _)
        (fun t ht v hv => List.mem_flatMap.mpr ⟨t, ht, hv⟩)
        hAux
      refine ⟨multiStateInv_params_nodup hSound.1, ?_⟩
      intro p hp t ht hIn
      exact multiStateInv_params_not_mem hSound.1 p hp (List.mem_flatMap.mpr ⟨t, ht, hIn⟩)

/-! ## Part C: Scope-Aware Alpha-Normalization & Denotational Semantics -/

/-- Alpha-normalized term AST mirroring `normalize.rs` & `equivalence.rs`:
    bound variables become positional binder indices (`$l0`, `$l1`, ...),
    free variables keep their literal names, and binder LHS names are erased. -/
inductive NormTerm where
  | bound (idx : Nat)
  | free (x : String)
  | lit (l : Lit)
  | ty (t : GroundTy)
  | op (o : BinOp)
  | binOp (op : NormTerm) (e₁ e₂ : NormTerm)
  | letIn (val body : NormTerm)
  | lam (body : NormTerm)
  deriving DecidableEq, Repr

/-- Resolve a variable in a lexical scope stack (innermost binding wins). -/
def lookupScope (scope : List (String × Nat)) (x : String) : Option Nat :=
  match scope with
  | [] => none
  | (k, idx) :: rest => if k == x then some idx else lookupScope rest x

/-- Lexical-scope alpha-normalization: maps bound variables to positional binder indices
    (`$l0`, `$l1`, ...) while preserving free variables verbatim, with inner bindings
    shadowing outer bindings. -/
def alphaNorm (scope : List (String × Nat)) : Term → NormTerm
  | .var x =>
      match lookupScope scope x with
      | some idx => .bound idx
      | none => .free x
  | .lit l => .lit l
  | .ty t => .ty t
  | .op o => .op o
  | .binOp op e₁ e₂ => .binOp (alphaNorm scope op) (alphaNorm scope e₁) (alphaNorm scope e₂)
  | .letIn x val body =>
      .letIn (alphaNorm scope val) (alphaNorm ((x, scope.length) :: scope) body)
  | .lam x body =>
      .lam (alphaNorm ((x, scope.length) :: scope) body)

/-! ### Non-Circular Denotational Semantics (`Val` & `eval`) -/

/-- First-order atomic runtime values (strictly positive base domain for `Val`). -/
inductive AtomVal where
  | nat (n : Nat)
  | int (z : Int)
  | bool (b : Bool)
  | str (s : String)
  | ty (t : GroundTy)
  | op (o : BinOp)
  | err
  deriving DecidableEq, Repr

/-- Strictly positive denotational semantic domain supporting arbitrary-depth curried lambdas
    and `letIn`-bound functions without any negative recursive occurrence. -/
inductive Val where
  | atom (a : AtomVal)
  | fn (f : AtomVal → Val)

/-- Update a denotational environment at variable `x`. -/
def updateEnv (env : String → Val) (x : String) (v : Val) : String → Val :=
  fun y => if y == x then v else env y

/-- Total binary operator semantics on denotational values. -/
def applyBinOp (opV v₁ v₂ : Val) : Val :=
  match opV, v₁, v₂ with
  | .atom (.op .add), .atom (.nat a), .atom (.nat b) => .atom (.nat (a + b))
  | .atom (.op .sub), .atom (.nat a), .atom (.nat b) => .atom (.nat (a - b))
  | .atom (.op .mul), .atom (.nat a), .atom (.nat b) => .atom (.nat (a * b))
  | .atom (.op .add), .atom (.int a), .atom (.int b) => .atom (.int (a + b))
  | .atom (.op .sub), .atom (.int a), .atom (.int b) => .atom (.int (a - b))
  | .atom (.op .mul), .atom (.int a), .atom (.int b) => .atom (.int (a * b))
  | .atom (.op .eq), .atom a, .atom b => .atom (.bool (a == b))
  | .atom (.op .and), .atom (.bool a), .atom (.bool b) => .atom (.bool (a && b))
  | .atom (.op .or), .atom (.bool a), .atom (.bool b) => .atom (.bool (a || b))
  | _, _, _ => .atom .err

/-- Evaluate a literal to its denotational value. -/
def evalLit : Lit → Val
  | .nat n => .atom (.nat n)
  | .int z => .atom (.int z)
  | .bool b => .atom (.bool b)
  | .str s => .atom (.str s)

/-- Non-circular denotational evaluation of `Term` under environment `env : String → Val`. -/
def eval (env : String → Val) : Term → Val
  | .var x => env x
  | .lit l => evalLit l
  | .ty t => .atom (.ty t)
  | .op o => .atom (.op o)
  | .binOp op e₁ e₂ => applyBinOp (eval env op) (eval env e₁) (eval env e₂)
  | .letIn x val body => eval (updateEnv env x (eval env val)) body
  | .lam x body => .fn (fun a => eval (updateEnv env x (.atom a)) body)

/-! ### Semantic No-Capture Theorem (`fresh_hole_no_capture`) -/

/-- Evaluation depends only on the values assigned to a term's free variables. -/
theorem eval_eq_of_freeVars_eq {env₁ env₂ : String → Val} (t : Term)
    (hAgree : ∀ x ∈ freeVars t, env₁ x = env₂ x) :
    eval env₁ t = eval env₂ t := by
  induction t generalizing env₁ env₂ with
  | var x => exact hAgree x List.mem_cons_self
  | lit _ | ty _ | op _ => rfl
  | binOp op e₁ e₂ ihOp ih1 ih2 =>
    simp only [eval]
    rw [ihOp, ih1, ih2]
    · intro x hx; exact hAgree x (by simp [freeVars, hx])
    · intro x hx; exact hAgree x (by simp [freeVars, hx])
    · intro x hx; exact hAgree x (by simp [freeVars, hx])
  | letIn x val body ihV ihB =>
    simp only [eval]
    have hV : eval env₁ val = eval env₂ val :=
      ihV (fun y hy => hAgree y (by simp [freeVars, hy]))
    rw [hV]
    apply ihB
    intro y hy
    simp only [updateEnv]
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte]
      have hne : y ≠ x := fun hEq => hyx (by simp [hEq])
      exact hAgree y (by simp [freeVars, hy, hne])
  | lam x body ihB =>
    simp only [eval]
    congr 1
    funext a
    apply ihB
    intro y hy
    simp only [updateEnv]
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte]
      have hne : y ≠ x := fun hEq => hyx (by simp [hEq])
      exact hAgree y (by simp [freeVars, hy, hne])

/-- Closed terms evaluate identically in every environment (immune to any enclosing binder). -/
theorem eval_closed_independent {t : Term} (hClosed : isClosed t) (env₁ env₂ : String → Val) :
    eval env₁ t = eval env₂ t :=
  eval_eq_of_freeVars_eq t (fun x hx => by simp [isClosed] at hClosed; simp [hClosed] at hx)

/-- Extend a runtime environment `ρ` with the evaluated bindings of a substitution list `env`. -/
def bindSubstVal (ρ : String → Val) (env : List (String × Term)) : String → Val :=
  fun x =>
    match lookupEnv env x with
    | some v => eval ρ v
    | none => ρ x

private theorem bindSubstVal_updateEnv_comm (ρ : String → Val) (env : List (String × Term))
    (x : String) (w : Val)
    (hClosedEnv : ∀ kv ∈ env, isClosed kv.2)
    (hFresh : x ∉ env.map Prod.fst) :
    bindSubstVal (updateEnv ρ x w) env = updateEnv (bindSubstVal ρ env) x w := by
  funext y
  simp only [bindSubstVal, updateEnv]
  by_cases hyx : y = x
  · subst hyx
    simp [lookupEnv_none_of_not_mem hFresh]
  · have hbeq : (y == x) = false := beq_false_of_ne hyx
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases hLk : lookupEnv env y with
    | none => rfl
    | some v => exact eval_closed_independent (hClosedEnv (y, v) (mem_of_lookupEnv_some hLk)) _ _

/-- **Theorem 5 (`fresh_hole_no_capture`)**: Substituting closed literals / ground types /
    free ops for fresh parameters disjoint from all binders in `t`:
    1. introduces zero new free variables (no variable capture), and
    2. evaluates identically to binding those parameter values outside `t` — never captured
       by any enclosing `letIn` or `lam` binder! -/
theorem fresh_hole_no_capture (env : List (String × Term)) (t : Term)
    (hClosedEnv : ∀ kv ∈ env, isClosed kv.2)
    (hFreshBinders : ∀ b ∈ boundVars t, b ∉ env.map Prod.fst) :
    (∀ y ∈ freeVars (subst env t), y ∈ freeVars t ∧ y ∉ env.map Prod.fst) ∧
    (∀ ρ, eval ρ (subst env t) = eval (bindSubstVal ρ env) t) := by
  refine ⟨freeVars_subst_closed env hClosedEnv t, ?_⟩
  intro ρ
  induction t generalizing ρ with
  | var x =>
    simp only [subst, eval, bindSubstVal]
    cases hLk : lookupEnv env x <;> rfl
  | lit _ | ty _ | op _ => rfl
  | binOp op e₁ e₂ ihOp ih1 ih2 =>
    simp only [subst, eval]
    rw [ihOp (fun b hb => hFreshBinders b (by simp [boundVars, hb])) ρ,
        ih1 (fun b hb => hFreshBinders b (by simp [boundVars, hb])) ρ,
        ih2 (fun b hb => hFreshBinders b (by simp [boundVars, hb])) ρ]
  | letIn x val body ihV ihB =>
    have hxFresh : x ∉ env.map Prod.fst := hFreshBinders x (by simp [boundVars])
    have hRem : removeKey env x = env := removeKey_eq_self_of_not_mem hxFresh
    simp only [subst, hRem, eval]
    rw [ihV (fun b hb => hFreshBinders b (by simp [boundVars, hb])) ρ]
    rw [ihB (fun b hb => hFreshBinders b (by simp [boundVars, hb]))]
    rw [bindSubstVal_updateEnv_comm ρ env x _ hClosedEnv hxFresh]
  | lam x body ihB =>
    have hxFresh : x ∉ env.map Prod.fst := hFreshBinders x (by simp [boundVars])
    have hRem : removeKey env x = env := removeKey_eq_self_of_not_mem hxFresh
    simp only [subst, hRem, eval]
    congr 1
    funext a
    rw [ihB (fun b hb => hFreshBinders b (by simp [boundVars, hb]))]
    rw [bindSubstVal_updateEnv_comm ρ env x (.atom a) hClosedEnv hxFresh]

/-- Direct corollary of `fresh_hole_no_capture` for `antiUnifyPair`: evaluating `t₁` (or `t₂`)
    equals evaluating the generalized `res.template` with hole parameters bound outside it. -/
theorem anti_unify_no_capture_eval (maxP : Nat) (fresh : String) (t₁ t₂ : Term)
    (res : AntiUnifyResult)
    (h : antiUnifyPair maxP fresh t₁ t₂ = some res) (ρ : String → Val) :
    eval (bindSubstVal ρ res.leftArgs) res.template = eval ρ t₁ ∧
    eval (bindSubstVal ρ res.rightArgs) res.template = eval ρ t₂ := by
  rcases anti_unify_args_closed_and_binders_fresh maxP fresh t₁ t₂ res h with ⟨hClL, hClR, hBnd⟩
  have hL := (fresh_hole_no_capture res.leftArgs res.template hClL (fun b hb => (hBnd b hb).1)).2 ρ
  have hR := (fresh_hole_no_capture res.rightArgs res.template hClR (fun b hb => (hBnd b hb).2)).2 ρ
  have hRL := anti_unify_roundtrip_left maxP fresh t₁ t₂ res h
  have hRR := anti_unify_roundtrip_right maxP fresh t₁ t₂ res h
  simp only [instantiate] at hRL hRR
  exact ⟨hL.symm.trans (congrArg (eval ρ) hRL), hR.symm.trans (congrArg (eval ρ) hRR)⟩

/-! ### Scope-Aware Alpha-Normalization Soundness (`alpha_norm_eq_implies_eval_eq`) -/

/-- Relational invariant pairing two lexical scope stacks and two denotational environments:
    - both scope stacks have the same depth `n` and every recorded binder index is `< n`,
    - variables resolving to the same binder index `k` denote equal values,
    - free variables (not in either scope) denote equal values. -/
private structure ScopeEnvCompat (scope₁ scope₂ : List (String × Nat))
    (env₁ env₂ : String → Val) : Prop where
  lenEq : scope₁.length = scope₂.length
  lt₁ : ∀ p ∈ scope₁, p.2 < scope₁.length
  lt₂ : ∀ p ∈ scope₂, p.2 < scope₂.length
  boundEq : ∀ x y k, lookupScope scope₁ x = some k → lookupScope scope₂ y = some k → env₁ x = env₂ y
  freeEq : ∀ x, lookupScope scope₁ x = none → lookupScope scope₂ x = none → env₁ x = env₂ x

private theorem mem_of_lookupScope_some {scope : List (String × Nat)} {x : String} {k : Nat}
    (hLk : lookupScope scope x = some k) : (x, k) ∈ scope := by
  induction scope with
  | nil => simp [lookupScope] at hLk
  | cons q qs ih =>
    rcases q with ⟨z, j⟩
    simp only [lookupScope] at hLk
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk
      subst hLk
      exact List.mem_cons_self
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hLk
      exact List.mem_cons_of_mem _ (ih hLk)

private theorem lookupScope_lt {scope : List (String × Nat)} {x : String} {k : Nat}
    (hLt : ∀ p ∈ scope, p.2 < scope.length)
    (hLk : lookupScope scope x = some k) : k < scope.length :=
  hLt (x, k) (mem_of_lookupScope_some hLk)

private theorem scopeEnvCompat_extend {scope₁ scope₂ : List (String × Nat)}
    {env₁ env₂ : String → Val}
    (hCompat : ScopeEnvCompat scope₁ scope₂ env₁ env₂)
    (x₁ x₂ : String) (v : Val) :
    ScopeEnvCompat ((x₁, scope₁.length) :: scope₁) ((x₂, scope₂.length) :: scope₂)
      (updateEnv env₁ x₁ v) (updateEnv env₂ x₂ v) := by
  have hLenEq : scope₁.length = scope₂.length := hCompat.lenEq
  refine ⟨by simp [hLenEq], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hTail
    · simp
    · exact Nat.lt_succ_of_lt (hCompat.lt₁ p hTail)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hTail
    · simp
    · exact Nat.lt_succ_of_lt (hCompat.lt₂ p hTail)
  · intro a b k hLk₁ hLk₂
    simp only [lookupScope] at hLk₁ hLk₂
    by_cases ha : x₁ = a
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk₁
      by_cases hb : x₂ = b
      · subst hb
        simp [updateEnv]
      · have hbeq : (x₂ == b) = false := beq_false_of_ne hb
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hLk₂
        have hkLt : k < scope₂.length := lookupScope_lt hCompat.lt₂ hLk₂
        omega
    · have hbeqa : (x₁ == a) = false := beq_false_of_ne ha
      simp only [hbeqa, Bool.false_eq_true, ↓reduceIte] at hLk₁
      by_cases hb : x₂ = b
      · subst hb
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk₂
        have hkLt : k < scope₁.length := lookupScope_lt hCompat.lt₁ hLk₁
        omega
      · have hbeqb : (x₂ == b) = false := beq_false_of_ne hb
        simp only [hbeqb, Bool.false_eq_true, ↓reduceIte] at hLk₂
        have ha' : (a == x₁) = false := beq_false_of_ne (Ne.symm ha)
        have hb' : (b == x₂) = false := beq_false_of_ne (Ne.symm hb)
        simp only [updateEnv, ha', hb', Bool.false_eq_true, ↓reduceIte]
        exact hCompat.boundEq a b k hLk₁ hLk₂
  · intro a hNone₁ hNone₂
    simp only [lookupScope] at hNone₁ hNone₂
    have ha : x₁ ≠ a := by
      intro hEq; subst hEq; simp at hNone₁
    have hb : x₂ ≠ a := by
      intro hEq; subst hEq; simp at hNone₂
    have hbeqa : (x₁ == a) = false := beq_false_of_ne ha
    have hbeqb : (x₂ == a) = false := beq_false_of_ne hb
    simp only [hbeqa, Bool.false_eq_true, ↓reduceIte] at hNone₁
    simp only [hbeqb, Bool.false_eq_true, ↓reduceIte] at hNone₂
    have ha' : (a == x₁) = false := beq_false_of_ne (Ne.symm ha)
    have hb' : (a == x₂) = false := beq_false_of_ne (Ne.symm hb)
    simp only [updateEnv, ha', hb', Bool.false_eq_true, ↓reduceIte]
    exact hCompat.freeEq a hNone₁ hNone₂

private theorem alphaNorm_eval_aux :
    ∀ (t₁ t₂ : Term) (scope₁ scope₂ : List (String × Nat)) (env₁ env₂ : String → Val),
      ScopeEnvCompat scope₁ scope₂ env₁ env₂ →
      alphaNorm scope₁ t₁ = alphaNorm scope₂ t₂ →
      eval env₁ t₁ = eval env₂ t₂ := by
  intro t₁
  induction t₁ with
  | var x =>
    intro t₂ scope₁ scope₂ env₁ env₂ hCompat hNorm
    cases t₂ with
    | var y =>
      simp only [alphaNorm] at hNorm
      cases hL1 : lookupScope scope₁ x with
      | some k₁ =>
        rw [hL1] at hNorm
        cases hL2 : lookupScope scope₂ y with
        | some k₂ =>
          rw [hL2] at hNorm
          injection hNorm with hk
          subst hk
          exact hCompat.boundEq x y k₁ hL1 hL2
        | none => rw [hL2] at hNorm; cases hNorm
      | none =>
        rw [hL1] at hNorm
        cases hL2 : lookupScope scope₂ y with
        | some _ => rw [hL2] at hNorm; cases hNorm
        | none =>
          rw [hL2] at hNorm
          injection hNorm with hxy
          subst hxy
          exact hCompat.freeEq x hL1 hL2
    | lit _ | ty _ | op _ | binOp _ _ _ | letIn _ _ _ | lam _ _ =>
      simp only [alphaNorm] at hNorm
      cases hL1 : lookupScope scope₁ x <;> rw [hL1] at hNorm <;> cases hNorm
  | lit l =>
    intro t₂ scope₁ scope₂ env₁ env₂ _ hNorm
    cases t₂ with
    | lit l₂ =>
      simp only [alphaNorm, NormTerm.lit.injEq] at hNorm
      subst hNorm; rfl
    | var y =>
      simp only [alphaNorm] at hNorm
      cases hL2 : lookupScope scope₂ y <;> rw [hL2] at hNorm <;> cases hNorm
    | ty _ | op _ | binOp _ _ _ | letIn _ _ _ | lam _ _ => cases hNorm
  | ty t =>
    intro t₂ scope₁ scope₂ env₁ env₂ _ hNorm
    cases t₂ with
    | ty t₂ =>
      simp only [alphaNorm, NormTerm.ty.injEq] at hNorm
      subst hNorm; rfl
    | var y =>
      simp only [alphaNorm] at hNorm
      cases hL2 : lookupScope scope₂ y <;> rw [hL2] at hNorm <;> cases hNorm
    | lit _ | op _ | binOp _ _ _ | letIn _ _ _ | lam _ _ => cases hNorm
  | op o =>
    intro t₂ scope₁ scope₂ env₁ env₂ _ hNorm
    cases t₂ with
    | op o₂ =>
      simp only [alphaNorm, NormTerm.op.injEq] at hNorm
      subst hNorm; rfl
    | var y =>
      simp only [alphaNorm] at hNorm
      cases hL2 : lookupScope scope₂ y <;> rw [hL2] at hNorm <;> cases hNorm
    | lit _ | ty _ | binOp _ _ _ | letIn _ _ _ | lam _ _ => cases hNorm
  | binOp op₁ a₁ b₁ ihOp ihA ihB =>
    intro t₂ scope₁ scope₂ env₁ env₂ hCompat hNorm
    cases t₂ with
    | binOp op₂ a₂ b₂ =>
      simp only [alphaNorm, NormTerm.binOp.injEq] at hNorm
      rcases hNorm with ⟨hOp, hA, hB⟩
      simp only [eval]
      rw [ihOp op₂ scope₁ scope₂ env₁ env₂ hCompat hOp,
          ihA a₂ scope₁ scope₂ env₁ env₂ hCompat hA,
          ihB b₂ scope₁ scope₂ env₁ env₂ hCompat hB]
    | var y =>
      simp only [alphaNorm] at hNorm
      cases hL2 : lookupScope scope₂ y <;> rw [hL2] at hNorm <;> cases hNorm
    | lit _ | ty _ | op _ | letIn _ _ _ | lam _ _ => cases hNorm
  | letIn x₁ v₁ b₁ ihV ihB =>
    intro t₂ scope₁ scope₂ env₁ env₂ hCompat hNorm
    cases t₂ with
    | letIn x₂ v₂ b₂ =>
      simp only [alphaNorm, NormTerm.letIn.injEq] at hNorm
      rcases hNorm with ⟨hV, hB⟩
      have hvEq : eval env₁ v₁ = eval env₂ v₂ := ihV v₂ scope₁ scope₂ env₁ env₂ hCompat hV
      simp only [eval, hvEq]
      exact ihB b₂ _ _ _ _ (scopeEnvCompat_extend hCompat x₁ x₂ (eval env₂ v₂)) hB
    | var y =>
      simp only [alphaNorm] at hNorm
      cases hL2 : lookupScope scope₂ y <;> rw [hL2] at hNorm <;> cases hNorm
    | lit _ | ty _ | op _ | binOp _ _ _ | lam _ _ => cases hNorm
  | lam x₁ b₁ ihB =>
    intro t₂ scope₁ scope₂ env₁ env₂ hCompat hNorm
    cases t₂ with
    | lam x₂ b₂ =>
      simp only [alphaNorm, NormTerm.lam.injEq] at hNorm
      simp only [eval]
      congr 1
      funext a
      exact ihB b₂ _ _ _ _ (scopeEnvCompat_extend hCompat x₁ x₂ (.atom a)) hNorm
    | var y =>
      simp only [alphaNorm] at hNorm
      cases hL2 : lookupScope scope₂ y <;> rw [hL2] at hNorm <;> cases hNorm
    | lit _ | ty _ | op _ | binOp _ _ _ | letIn _ _ _ => cases hNorm

/-- **Theorem 6 (`alpha_norm_eq_implies_eval_eq`)**: If two terms have identical top-level
    scope-aware alpha-normal forms (`alphaNorm [] t₁ = alphaNorm [] t₂`), then they are
    denotationally equal under every environment `env : String → Val`, even under arbitrary
    nested `letIn`/`lam` shadowing. -/
theorem alpha_norm_eq_implies_eval_eq (t₁ t₂ : Term)
    (hNorm : alphaNorm [] t₁ = alphaNorm [] t₂) :
    ∀ env, eval env t₁ = eval env t₂ := by
  intro env
  have hCompat : ScopeEnvCompat [] [] env env :=
    ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ _ _ h _ => by simp [lookupScope] at h),
     (fun _ _ _ => rfl)⟩
  exact alphaNorm_eval_aux t₁ t₂ [] [] env env hCompat hNorm

/-- **End-to-End Combined Soundness (Parts B + C)**: If `t₁` is alpha-equivalent to `t₁'`
    and `antiUnifyPair` generalizes `(t₁', t₂)` into `res`, then instantiating `res.template`
    with `res.leftArgs` (or binding hole arguments externally) is denotationally identical to
    `t₁` under every environment, and with `res.rightArgs` is denotationally identical to `t₂`. -/
theorem alpha_equiv_anti_unify_eval_sound (maxP : Nat) (fresh : String)
    (t₁ t₁' t₂ : Term) (res : AntiUnifyResult)
    (hAlpha : alphaNorm [] t₁ = alphaNorm [] t₁')
    (hAU : antiUnifyPair maxP fresh t₁' t₂ = some res) :
    ∀ env,
      eval env (instantiate res.template res.leftArgs) = eval env t₁ ∧
      eval env (instantiate res.template res.rightArgs) = eval env t₂ := by
  intro env
  have hL := anti_unify_roundtrip_left maxP fresh t₁' t₂ res hAU
  have hR := anti_unify_roundtrip_right maxP fresh t₁' t₂ res hAU
  have hEvalAlpha := alpha_norm_eq_implies_eval_eq t₁ t₁' hAlpha env
  exact ⟨by rw [hL, hEvalAlpha], by rw [hR]⟩

/-! ### Executable Sanity Examples (Kernel-Verified by `decide`) -/

/-- Shadowed `let`-bindings normalize identically to distinct renamed bindings. -/
example :
    alphaNorm [] (.letIn "x" (.lit (.nat 1)) (.letIn "x" (.lit (.nat 2)) (.var "x"))) =
    alphaNorm [] (.letIn "a" (.lit (.nat 1)) (.letIn "b" (.lit (.nat 2)) (.var "b"))) := by
  decide

/-- Inner shadowing changes resolution compared to referring to the outer binding. -/
example :
    alphaNorm [] (.letIn "x" (.lit (.nat 1)) (.letIn "x" (.lit (.nat 2)) (.var "x"))) ≠
    alphaNorm [] (.letIn "x" (.lit (.nat 1)) (.letIn "y" (.lit (.nat 2)) (.var "x"))) := by
  decide

/-- Hole deduplication: a recurring divergent literal pair `(42, 99)` yields 1 hole, not 2. -/
example :
    (antiUnifyPair 2 "p"
      (Term.mkBinOp .add (.lit (.nat 42)) (.lit (.nat 42)))
      (Term.mkBinOp .add (.lit (.nat 99)) (.lit (.nat 99)))).map (fun r => r.params.length) =
    some 1 := by
  decide

/-- Parameter cap enforcement: 2 distinct divergent literals fail when `maxP = 1`. -/
example :
    antiUnifyPair 1 "p"
      (Term.mkBinOp .add (.lit (.nat 1)) (.lit (.nat 2)))
      (Term.mkBinOp .add (.lit (.nat 3)) (.lit (.nat 4))) = none := by
  decide

/-- Operator + literal anti-unification works cleanly in tandem. -/
example :
    (antiUnifyPair 2 "p"
      (Term.mkBinOp .add (.var "x") (.lit (.nat 10)))
      (Term.mkBinOp .mul (.var "x") (.lit (.nat 20)))).map (fun r => r.params.length) =
    some 2 := by
  decide

/-- Binder LHS guard: differing binder names are never abstracted into holes. -/
example :
    antiUnifyPair 4 "p"
      (.letIn "x" (.lit (.nat 1)) (.var "x"))
      (.letIn "y" (.lit (.nat 2)) (.var "y")) = none := by
  decide

end VeinAntiUnifySound
