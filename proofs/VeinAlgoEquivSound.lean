/-!
# Formal Lean 4 Soundness Proof of Vein's `algo_equiv.rs` E-Graph Rewrite Rules

Standalone Lean 4.36.0 proof (zero Mathlib, zero `sorry`, zero `admit`, zero
custom `axiom`s, zero `bv_decide` compiler trust) establishing the semantic
soundness of every algebraic rewrite rule and equivalence closure step in
`crates/vein-core/src/algo_equiv.rs`.

## Structure
1. **Typed Semantic Domain & Expression AST**:
   `Ty`, `Ty.denote`, `UnaryOp`, `BinOp`, `Term`, `Env`, and total semantic
   evaluation `eval : Env → Term τ → τ.denote` covering `Bool`, wrapping
   `UInt64` / `BitVec 64`, signed wrapping `Int64`, `UInt8` ASCII predicates,
   `Option α`, `Except ε α`, and `List α` (`all`, `any`, `foldl`).
2. **Value-Level Soundness Lemmas**:
   Formal proofs for every rewrite family in `algo_equiv.rs`:
   - Boolean algebra, De Morgan, double negation, absorption, identity,
     annihilation, `if`-elimination/inversion, guard chains, and ASCII lower-hex
     equivalence.
   - Exact Rust wrapping `UInt64` / `BitVec 64` and `Int64` arithmetic,
     bitwise laws (including mask-complement partitioning), comparison flips,
     comparison negations, and `min`/`max`/clamp laws.
   - `Option` and `Except` (`Result`) combinator-vs-`match` equivalences.
   - `List` / iterator `all`/`any` duality, `foldl` append, imperative
     accumulator sum-loop vs `foldl`, and early-return `for`-loop equivalences.
3. **E-Graph Equivalence Closure Soundness**:
   Inductive congruence closure `EGraphEquiv rules t₁ t₂`, meta-theorem
   `egraph_closure_sound`, concrete `VeinRules` relation encoding the rewrite
   rules on `Term`, proof `vein_rules_sound`, and instantiated soundness theorem
   `vein_egraph_sound`.
-/

namespace VeinAlgoEquivSound

/-! ## 1. Typed Semantic Domain & Expression AST -/

/-- Types represented in Vein's pure algebraic equivalence IR. -/
inductive Ty where
  | bool
  | u64
  | i64
  | u8
  | opt (α : Ty)
  | exc (ε α : Ty)
  | list (α : Ty)
  deriving DecidableEq

/-- Semantic denotation of each IR type in Lean 4's core library. -/
abbrev Ty.denote : Ty → Type
  | .bool => Bool
  | .u64 => UInt64
  | .i64 => Int64
  | .u8 => UInt8
  | .opt α => Option α.denote
  | .exc ε α => Except ε.denote α.denote
  | .list α => List α.denote

/-- Helper structural list equality parameterized by an element equality predicate. -/
def listBeq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listBeq eq xs ys
  | _, _ => false

theorem listBeq_comm {α : Type} {eq : α → α → Bool}
    (hcomm : ∀ a b, eq a b = eq b a) :
    ∀ (xs ys : List α), listBeq eq xs ys = listBeq eq ys xs
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | x :: xs, y :: ys => by
      simp only [listBeq, hcomm x y, listBeq_comm hcomm xs ys]

/-- Structural boolean equality on every denoted IR type. -/
def Ty.beq : (τ : Ty) → τ.denote → τ.denote → Bool
  | .bool, a, b => a == b
  | .u64, a, b => a == b
  | .i64, a, b => a == b
  | .u8, a, b => a == b
  | .opt α, some a, some b => Ty.beq α a b
  | .opt _, none, none => true
  | .opt _, _, _ => false
  | .exc _ α, .ok a, .ok b => Ty.beq α a b
  | .exc ε _, .error a, .error b => Ty.beq ε a b
  | .exc _ _, _, _ => false
  | .list α, xs, ys => listBeq (Ty.beq α) xs ys

private theorem lawful_beq_comm {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := fun heq => h heq.symm
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

theorem ty_beq_comm : ∀ (τ : Ty) (a b : τ.denote), Ty.beq τ a b = Ty.beq τ b a
  | .bool, a, b => by cases a <;> cases b <;> rfl
  | .u64, a, b => lawful_beq_comm a b
  | .i64, a, b => lawful_beq_comm a b
  | .u8, a, b => lawful_beq_comm a b
  | .opt α, a, b => by
      cases a <;> cases b <;> simp only [Ty.beq]
      exact ty_beq_comm α _ _
  | .exc ε α, a, b => by
      cases a <;> cases b <;> simp only [Ty.beq]
      · exact ty_beq_comm ε _ _
      · exact ty_beq_comm α _ _
  | .list α, xs, ys =>
      listBeq_comm (ty_beq_comm α) xs ys

/-- Rust `u8::is_ascii_hexdigit`: `'0'..='9' | 'a'..='f' | 'A'..='F'`. -/
def isAsciiHexDigit (b : UInt8) : Bool :=
  (decide (48 ≤ b) && decide (b ≤ 57)) ||
  (decide (97 ≤ b) && decide (b ≤ 102)) ||
  (decide (65 ≤ b) && decide (b ≤ 70))

/-- Rust `u8::is_ascii_uppercase`: `'A'..='Z'`. -/
def isAsciiUppercase (b : UInt8) : Bool :=
  decide (65 ≤ b) && decide (b ≤ 90)

/-- Canonical Vein predicate `::__vein_sem::is_ascii_lower_hex`: `'0'..='9' | 'a'..='f'`. -/
def isAsciiLowerHex (b : UInt8) : Bool :=
  (decide (48 ≤ b) && decide (b ≤ 57)) ||
  (decide (97 ≤ b) && decide (b ≤ 102))

/-- Rust `Result::is_ok` for Lean `Except`. -/
def exceptIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Rust `Result::is_err` for Lean `Except`. -/
def exceptIsErr {ε α : Type} : Except ε α → Bool
  | .ok _ => false
  | .error _ => true

/-- Rust `Result::unwrap_or` for Lean `Except`. -/
def exceptUnwrapOr {ε α : Type} (e : Except ε α) (d : α) : α :=
  match e with
  | .ok v => v
  | .error _ => d

/-- Pure unary operators modeled from `algo_equiv.rs`. -/
inductive UnaryOp : Ty → Ty → Type where
  | boolNot : UnaryOp .bool .bool
  | bitNotU64 : UnaryOp .u64 .u64
  | negI64 : UnaryOp .i64 .i64
  | isAsciiHexDigit : UnaryOp .u8 .bool
  | isAsciiUppercase : UnaryOp .u8 .bool
  | isAsciiLowerHex : UnaryOp .u8 .bool
  | optIsSome : {α : Ty} → UnaryOp (.opt α) .bool
  | optIsNone : {α : Ty} → UnaryOp (.opt α) .bool
  | excIsOk : {ε α : Ty} → UnaryOp (.exc ε α) .bool
  | excIsErr : {ε α : Ty} → UnaryOp (.exc ε α) .bool
  | excOk : {ε α : Ty} → UnaryOp (.exc ε α) (.opt α)

/-- Pure binary operators modeled from `algo_equiv.rs`. -/
inductive BinOp : Ty → Ty → Ty → Type where
  | and : BinOp .bool .bool .bool
  | or : BinOp .bool .bool .bool
  | eq : {τ : Ty} → BinOp τ τ .bool
  | ne : {τ : Ty} → BinOp τ τ .bool
  | ltU64 : BinOp .u64 .u64 .bool
  | leU64 : BinOp .u64 .u64 .bool
  | gtU64 : BinOp .u64 .u64 .bool
  | geU64 : BinOp .u64 .u64 .bool
  | ltI64 : BinOp .i64 .i64 .bool
  | leI64 : BinOp .i64 .i64 .bool
  | gtI64 : BinOp .i64 .i64 .bool
  | geI64 : BinOp .i64 .i64 .bool
  | addU64 : BinOp .u64 .u64 .u64
  | subU64 : BinOp .u64 .u64 .u64
  | mulU64 : BinOp .u64 .u64 .u64
  | bitAndU64 : BinOp .u64 .u64 .u64
  | bitOrU64 : BinOp .u64 .u64 .u64
  | bitXorU64 : BinOp .u64 .u64 .u64
  | minU64 : BinOp .u64 .u64 .u64
  | maxU64 : BinOp .u64 .u64 .u64
  | addI64 : BinOp .i64 .i64 .i64
  | subI64 : BinOp .i64 .i64 .i64
  | mulI64 : BinOp .i64 .i64 .i64
  | optUnwrapOr : {α : Ty} → BinOp (.opt α) α α
  | excUnwrapOr : {ε α : Ty} → BinOp (.exc ε α) α α
  | listAppend : {α : Ty} → BinOp (.list α) (.list α) (.list α)

/-- Intrinsically-typed pure expression AST mirroring `AlgoExpr` in `algo_equiv.rs`. -/
inductive Term : Ty → Type where
  | var : (τ : Ty) → Nat → Term τ
  | litBool : Bool → Term .bool
  | litU64 : UInt64 → Term .u64
  | litI64 : Int64 → Term .i64
  | litU8 : UInt8 → Term .u8
  | litNone : {α : Ty} → Term (.opt α)
  | litSome : {α : Ty} → Term α → Term (.opt α)
  | unary : {α β : Ty} → UnaryOp α β → Term α → Term β
  | binary : {α β γ : Ty} → BinOp α β γ → Term α → Term β → Term γ
  | ite : {α : Ty} → Term .bool → Term α → Term α → Term α
  | iterAll : {α : Ty} → Term (.list α) → Nat → Term .bool → Term .bool
  | iterAny : {α : Ty} → Term (.list α) → Nat → Term .bool → Term .bool
  | iterFold : {α β : Ty} → Term (.list α) → Term β → Nat → Nat → Term β → Term β
  | optMatch : {α β : Ty} → Term (.opt α) → Nat → Term β → Term β → Term β
  | optIsSomeAnd : {α : Ty} → Term (.opt α) → Nat → Term .bool → Term .bool
  | excMatchOk : {ε α β : Ty} → Term (.exc ε α) → Nat → Term β → Term β → Term β

/-- Typed variable environment mapping `(τ, idx)` to a semantic value `τ.denote`. -/
abbrev Env := (τ : Ty) → Nat → τ.denote

/-- Functional update of a typed environment at `(τ, idx)`. -/
def Env.set (env : Env) (τ : Ty) (idx : Nat) (v : τ.denote) : Env :=
  fun τ' idx' =>
    if h : τ' = τ then
      if idx' = idx then h ▸ v else env τ' idx'
    else
      env τ' idx'

theorem Env.set_same (env : Env) (τ : Ty) (idx : Nat) (v : τ.denote) :
    env.set τ idx v τ idx = v := by
  simp [Env.set]

/-- Semantic evaluation of unary operators. -/
def evalUnary : {α β : Ty} → UnaryOp α β → α.denote → β.denote
  | _, _, .boolNot, b => !b
  | _, _, .bitNotU64, x => ~~~x
  | _, _, .negI64, x => -x
  | _, _, .isAsciiHexDigit, b => isAsciiHexDigit b
  | _, _, .isAsciiUppercase, b => isAsciiUppercase b
  | _, _, .isAsciiLowerHex, b => isAsciiLowerHex b
  | _, _, .optIsSome, o => o.isSome
  | _, _, .optIsNone, o => o.isNone
  | _, _, .excIsOk, e => exceptIsOk e
  | _, _, .excIsErr, e => exceptIsErr e
  | _, _, .excOk, e => e.toOption

/-- Semantic evaluation of binary operators (exact Rust wrapping semantics for `UInt64`/`Int64`). -/
def evalBin : {α β γ : Ty} → BinOp α β γ → α.denote → β.denote → γ.denote
  | _, _, _, .and, a, b => a && b
  | _, _, _, .or, a, b => a || b
  | τ, _, _, .eq, a, b => Ty.beq τ a b
  | τ, _, _, .ne, a, b => !(Ty.beq τ a b)
  | _, _, _, .ltU64, a, b => decide (a < b)
  | _, _, _, .leU64, a, b => decide (a ≤ b)
  | _, _, _, .gtU64, a, b => decide (a > b)
  | _, _, _, .geU64, a, b => decide (a ≥ b)
  | _, _, _, .ltI64, a, b => decide (a < b)
  | _, _, _, .leI64, a, b => decide (a ≤ b)
  | _, _, _, .gtI64, a, b => decide (a > b)
  | _, _, _, .geI64, a, b => decide (a ≥ b)
  | _, _, _, .addU64, a, b => a + b
  | _, _, _, .subU64, a, b => a - b
  | _, _, _, .mulU64, a, b => a * b
  | _, _, _, .bitAndU64, a, b => a &&& b
  | _, _, _, .bitOrU64, a, b => a ||| b
  | _, _, _, .bitXorU64, a, b => a ^^^ b
  | _, _, _, .minU64, a, b => min a b
  | _, _, _, .maxU64, a, b => max a b
  | _, _, _, .addI64, a, b => a + b
  | _, _, _, .subI64, a, b => a - b
  | _, _, _, .mulI64, a, b => a * b
  | _, _, _, .optUnwrapOr, o, d => o.getD d
  | _, _, _, .excUnwrapOr, e, d => exceptUnwrapOr e d
  | _, _, _, .listAppend, xs, ys => xs ++ ys

/-- Total denotational evaluator for `Term`. -/
def eval (env : Env) : {τ : Ty} → Term τ → τ.denote
  | _, .var τ idx => env τ idx
  | _, .litBool b => b
  | _, .litU64 n => n
  | _, .litI64 n => n
  | _, .litU8 b => b
  | _, .litNone => none
  | _, .litSome a => some (eval env a)
  | _, .unary op a => evalUnary op (eval env a)
  | _, .binary op a b => evalBin op (eval env a) (eval env b)
  | _, .ite c t e => if eval env c then eval env t else eval env e
  | _, .iterAll (α := α) xs b pred =>
      (eval env xs).all (fun x => eval (env.set α b x) pred)
  | _, .iterAny (α := α) xs b pred =>
      (eval env xs).any (fun x => eval (env.set α b x) pred)
  | _, .iterFold (α := α) (β := β) xs init acc item body =>
      (eval env xs).foldl (fun a x => eval ((env.set β acc a).set α item x) body) (eval env init)
  | _, .optMatch (α := α) o b someBody noneBody =>
      match eval env o with
      | some v => eval (env.set α b v) someBody
      | none => eval env noneBody
  | _, .optIsSomeAnd (α := α) o b pred =>
      match eval env o with
      | some v => eval (env.set α b v) pred
      | none => false
  | _, .excMatchOk (α := α) e b okBody errBody =>
      match eval env e with
      | .ok v => eval (env.set α b v) okBody
      | .error _ => eval env errBody

/-! ## 2. Boolean, Guard, and ASCII Predicate Laws -/

theorem demorgan_and (a b : Bool) : (!(a && b)) = (!a || !b) := by
  cases a <;> cases b <;> rfl

theorem demorgan_or (a b : Bool) : (!(a || b)) = (!a && !b) := by
  cases a <;> cases b <;> rfl

theorem demorgan_and_rev (a b : Bool) : (!a && !b) = (!(a || b)) := by
  cases a <;> cases b <;> rfl

theorem demorgan_or_rev (a b : Bool) : (!a || !b) = (!(a && b)) := by
  cases a <;> cases b <;> rfl

theorem double_neg (a : Bool) : (!!a) = a := by
  cases a <;> rfl

theorem not_true_eq_false : (!true) = false := rfl

theorem not_false_eq_true : (!false) = true := rfl

theorem if_bool_elim (c : Bool) : (if c then true else false) = c := by
  cases c <;> rfl

theorem if_bool_neg (c : Bool) : (if c then false else true) = !c := by
  cases c <;> rfl

theorem if_cond_invert {α : Type} (c : Bool) (t e : α) :
    (if !c then t else e) = (if c then e else t) := by
  cases c <;> rfl

theorem if_then_true_eq_or (c e : Bool) : (if c then true else e) = (c || e) := by
  cases c <;> rfl

theorem if_else_false_eq_and (c t : Bool) : (if c then t else false) = (c && t) := by
  cases c <;> cases t <;> rfl

theorem if_same_branches {α : Type} (c : Bool) (t : α) : (if c then t else t) = t := by
  cases c <;> rfl

theorem guard_return_false_eq_and_not (c tail : Bool) :
    (if c then false else tail) = (!c && tail) := by
  cases c <;> rfl

theorem and_comm (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

theorem or_comm (a b : Bool) : (a || b) = (b || a) := by
  cases a <;> cases b <;> rfl

theorem and_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem or_assoc (a b c : Bool) : ((a || b) || c) = (a || (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_true_right (a : Bool) : (a && true) = a := by
  cases a <;> rfl

theorem and_true_left (a : Bool) : (true && a) = a := by
  cases a <;> rfl

theorem and_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

theorem and_false_left (a : Bool) : (false && a) = false := by
  cases a <;> rfl

theorem or_false_right (a : Bool) : (a || false) = a := by
  cases a <;> rfl

theorem or_false_left (a : Bool) : (false || a) = a := by
  cases a <;> rfl

theorem or_true_right (a : Bool) : (a || true) = true := by
  cases a <;> rfl

theorem or_true_left (a : Bool) : (true || a) = true := by
  cases a <;> rfl

theorem and_absorb_or (a b : Bool) : (a && (a || b)) = a := by
  cases a <;> cases b <;> rfl

theorem or_absorb_and (a b : Bool) : (a || (a && b)) = a := by
  cases a <;> cases b <;> rfl

theorem not_eq_iff {α : Type} [BEq α] (a b : α) : (!(a == b)) = (a != b) := rfl

theorem not_ne_iff {α : Type} [BEq α] (a b : α) : (!(a != b)) = (a == b) := by
  simp [bne]

theorem range_demorgan_u64 (x lo hi : UInt64) :
    (!(decide (x < lo) || decide (x > hi))) = (decide (x ≥ lo) && decide (x ≤ hi)) := by
  simp only [Bool.not_or, gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  by_cases h1 : x.toNat < lo.toNat <;> by_cases h2 : hi.toNat < x.toNat <;>
    simp [h1, h2] <;> omega

theorem ascii_lower_hex_equiv (b : UInt8) :
    (isAsciiHexDigit b && !isAsciiUppercase b) = isAsciiLowerHex b := by
  unfold isAsciiHexDigit isAsciiUppercase isAsciiLowerHex
  simp only [UInt8.le_iff_toNat_le]
  have h48 : (48 : UInt8).toNat = 48 := rfl
  have h57 : (57 : UInt8).toNat = 57 := rfl
  have h65 : (65 : UInt8).toNat = 65 := rfl
  have h70 : (70 : UInt8).toNat = 70 := rfl
  have h90 : (90 : UInt8).toNat = 90 := rfl
  have h97 : (97 : UInt8).toNat = 97 := rfl
  have h102 : (102 : UInt8).toNat = 102 := rfl
  rw [h48, h57, h65, h70, h90, h97, h102]
  by_cases h1 : 48 ≤ b.toNat <;> by_cases h2 : b.toNat ≤ 57 <;>
  by_cases h3 : 97 ≤ b.toNat <;> by_cases h4 : b.toNat ≤ 102 <;>
  by_cases h5 : 65 ≤ b.toNat <;> by_cases h6 : b.toNat ≤ 70 <;>
  by_cases h7 : b.toNat ≤ 90 <;>
  simp [h1, h2, h3, h4, h5, h6, h7] <;> omega

/-! ## 3. Bitwise & Wrapping `UInt64` / `BitVec 64` and `Int64` Laws -/

theorem add_comm_u64 (a b : UInt64) : a + b = b + a :=
  UInt64.add_comm a b

theorem add_assoc_u64 (a b c : UInt64) : a + b + c = a + (b + c) :=
  UInt64.add_assoc a b c

theorem add_zero_u64 (a : UInt64) : a + 0 = a :=
  UInt64.add_zero a

theorem mul_comm_u64 (a b : UInt64) : a * b = b * a :=
  UInt64.mul_comm a b

theorem mul_assoc_u64 (a b c : UInt64) : a * b * c = a * (b * c) :=
  UInt64.mul_assoc a b c

theorem mul_one_u64 (a : UInt64) : a * 1 = a :=
  UInt64.mul_one a

theorem mul_zero_u64 (a : UInt64) : a * 0 = 0 :=
  UInt64.mul_zero

theorem xor_comm_u64 (a b : UInt64) : a ^^^ b = b ^^^ a :=
  UInt64.xor_comm a b

theorem xor_assoc_u64 (a b c : UInt64) : a ^^^ b ^^^ c = a ^^^ (b ^^^ c) :=
  UInt64.xor_assoc a b c

theorem xor_self_u64 (a : UInt64) : a ^^^ a = 0 :=
  UInt64.xor_self

theorem xor_zero_u64 (a : UInt64) : a ^^^ 0 = a :=
  UInt64.xor_zero

theorem and_comm_u64 (a b : UInt64) : a &&& b = b &&& a :=
  UInt64.and_comm a b

theorem and_assoc_u64 (a b c : UInt64) : a &&& b &&& c = a &&& (b &&& c) :=
  UInt64.and_assoc a b c

theorem and_self_u64 (a : UInt64) : a &&& a = a :=
  UInt64.and_self

theorem or_comm_u64 (a b : UInt64) : a ||| b = b ||| a :=
  UInt64.or_comm a b

theorem or_assoc_u64 (a b c : UInt64) : a ||| b ||| c = a ||| (b ||| c) :=
  UInt64.or_assoc a b c

theorem or_self_u64 (a : UInt64) : a ||| a = a :=
  UInt64.or_self

theorem mask_complement_partition_u64 (n m : UInt64) :
    (n &&& m) ||| (n &&& ~~~m) = n := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
             BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
             Bool.true_and]
  cases n.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

theorem sub_self_u64 (a : UInt64) : a - a = 0 :=
  UInt64.sub_self a

theorem cmp_flip_lt_gt_u64 (a b : UInt64) : decide (a < b) = decide (b > a) := rfl

theorem cmp_flip_le_ge_u64 (a b : UInt64) : decide (a ≤ b) = decide (b ≥ a) := rfl

theorem not_lt_iff_ge_u64 (a b : UInt64) : (!decide (a < b)) = decide (a ≥ b) := by
  simp only [ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem not_le_iff_gt_u64 (a b : UInt64) : (!decide (a ≤ b)) = decide (a > b) := by
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  by_cases h : a.toNat ≤ b.toNat <;> simp [h] <;> omega

theorem not_gt_iff_le_u64 (a b : UInt64) : (!decide (a > b)) = decide (a ≤ b) := by
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  by_cases h : b.toNat < a.toNat <;> simp [h] <;> omega

theorem not_ge_iff_lt_u64 (a b : UInt64) : (!decide (a ≥ b)) = decide (a < b) := by
  simp only [ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega

theorem min_iff_ite_u64 (a b : UInt64) : min a b = if a ≤ b then a else b := rfl

theorem max_iff_ite_u64 (a b : UInt64) : max a b = if a ≤ b then b else a := rfl

theorem min_comm_u64 (a b : UInt64) : min a b = min b a := by
  simp only [min_iff_ite_u64]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a
  · simp [h1, h2]
    exact UInt64.le_antisymm h1 h2
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso
    rw [UInt64.le_iff_toNat_le] at h1 h2
    omega

theorem max_comm_u64 (a b : UInt64) : max a b = max b a := by
  simp only [max_iff_ite_u64]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a
  · simp [h1, h2]
    exact UInt64.le_antisymm h2 h1
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso
    rw [UInt64.le_iff_toNat_le] at h1 h2
    omega

theorem clamp_eq_min_max_u64 (x lo hi : UInt64) (h : lo ≤ hi) :
    min (max x lo) hi = if x < lo then lo else if x > hi then hi else x := by
  simp only [min_iff_ite_u64, max_iff_ite_u64, gt_iff_lt]
  rw [UInt64.le_iff_toNat_le] at h
  by_cases hxl : x < lo
  · have hle : x ≤ lo := by
      rw [UInt64.lt_iff_toNat_lt] at hxl
      rw [UInt64.le_iff_toNat_le]; omega
    have hlh : lo ≤ hi := by rw [UInt64.le_iff_toNat_le]; exact h
    simp [hxl, hle, hlh]
  · by_cases hle : x ≤ lo
    · have heq : x = lo := by
        apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        rw [UInt64.lt_iff_toNat_lt] at hxl
        rw [UInt64.le_iff_toNat_le] at hle
        change x.toNat = lo.toNat
        omega
      subst heq
      have hnhi : ¬(hi < x) := by
        rw [UInt64.lt_iff_toNat_lt]; omega
      have hxh : x ≤ hi := by rw [UInt64.le_iff_toNat_le]; exact h
      simp [hxl, hnhi, hxh]
    · by_cases hxh : x ≤ hi
      · have hnhi : ¬(hi < x) := by
          rw [UInt64.le_iff_toNat_le] at hxh
          rw [UInt64.lt_iff_toNat_lt]; omega
        simp [hxl, hle, hxh, hnhi]
      · have hhi : hi < x := by
          rw [UInt64.le_iff_toNat_le] at hxh
          rw [UInt64.lt_iff_toNat_lt]; omega
        simp [hxl, hle, hxh, hhi]

theorem add_comm_i64 (a b : Int64) : a + b = b + a :=
  Int64.add_comm a b

theorem add_assoc_i64 (a b c : Int64) : a + b + c = a + (b + c) :=
  Int64.add_assoc a b c

theorem add_zero_i64 (a : Int64) : a + 0 = a :=
  Int64.add_zero a

theorem mul_comm_i64 (a b : Int64) : a * b = b * a :=
  Int64.mul_comm a b

theorem mul_one_i64 (a : Int64) : a * 1 = a :=
  Int64.mul_one a

theorem sub_self_i64 (a : Int64) : a - a = 0 :=
  Int64.sub_self a

theorem cmp_flip_lt_gt_i64 (a b : Int64) : decide (a < b) = decide (b > a) := rfl

theorem cmp_flip_le_ge_i64 (a b : Int64) : decide (a ≤ b) = decide (b ≥ a) := rfl

theorem not_lt_iff_ge_i64 (a b : Int64) : (!decide (a < b)) = decide (a ≥ b) := by
  simp only [ge_iff_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
  by_cases h : a.toInt < b.toInt <;> simp [h] <;> omega

theorem not_le_iff_gt_i64 (a b : Int64) : (!decide (a ≤ b)) = decide (a > b) := by
  simp only [gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
  by_cases h : a.toInt ≤ b.toInt <;> simp [h] <;> omega

theorem not_gt_iff_le_i64 (a b : Int64) : (!decide (a > b)) = decide (a ≤ b) := by
  simp only [gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
  by_cases h : b.toInt < a.toInt <;> simp [h] <;> omega

theorem not_ge_iff_lt_i64 (a b : Int64) : (!decide (a ≥ b)) = decide (a < b) := by
  simp only [ge_iff_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
  by_cases h : b.toInt ≤ a.toInt <;> simp [h] <;> omega

/-! ## 4. `Option` and `Except` (`Result`) Laws -/

theorem option_is_some_not_is_none {α : Type} (o : Option α) :
    o.isSome = !o.isNone := by
  cases o <;> rfl

theorem option_unwrap_or_eq_match {α : Type} (o : Option α) (d : α) :
    o.getD d = match o with | some v => v | none => d := by
  cases o <;> rfl

theorem option_is_some_and_eq_match {α : Type} (o : Option α) (p : α → Bool) :
    (match o with | some v => p v | none => false) = (o.map p).getD false := by
  cases o <;> rfl

theorem option_map_id {α : Type} (o : Option α) :
    o.map id = o := by
  cases o <;> rfl

theorem except_ok_eq_match {ε α : Type} (e : Except ε α) :
    e.toOption = match e with | .ok v => some v | .error _ => none := by
  cases e <;> rfl

theorem except_is_ok_not_is_err {ε α : Type} (e : Except ε α) :
    exceptIsOk e = !exceptIsErr e := by
  cases e <;> rfl

theorem except_unwrap_or_eq_match {ε α : Type} (e : Except ε α) (d : α) :
    exceptUnwrapOr e d = match e with | .ok v => v | .error _ => d := by
  cases e <;> rfl

/-! ## 5. `List` / Iterator Duality and Loop-to-Fold Equivalence Laws -/

theorem all_any_duality {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = !(xs.any (fun x => !p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, List.any_cons, Bool.not_or, Bool.not_not, ih]

theorem any_all_duality {α : Type} (xs : List α) (p : α → Bool) :
    xs.any p = !(xs.all (fun x => !p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.any_cons, List.all_cons, Bool.not_and, Bool.not_not, ih]

theorem not_any_not_eq_all {α : Type} (xs : List α) (p : α → Bool) :
    (!(xs.any (fun x => !p x))) = xs.all p :=
  (all_any_duality xs p).symm

theorem not_all_not_eq_any {α : Type} (xs : List α) (p : α → Bool) :
    (!(xs.all (fun x => !p x))) = xs.any p :=
  (any_all_duality xs p).symm

theorem foldl_append {α β : Type} (f : β → α → β) (init : β) (xs ys : List α) :
    (xs ++ ys).foldl f init = ys.foldl f (xs.foldl f init) :=
  List.foldl_append

/-- Imperative mutable-accumulator wrapping sum loop (`for x in xs { acc = acc.wrapping_add(x); }`). -/
def sumLoopU64 : List UInt64 → UInt64 → UInt64
  | [], acc => acc
  | x :: xs, acc => sumLoopU64 xs (acc + x)

theorem fold_sum_equiv (xs : List UInt64) (acc : UInt64) :
    sumLoopU64 xs acc = xs.foldl (· + ·) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumLoopU64, List.foldl_cons]
      exact ih (acc + x)

/-- Imperative early-return loop (`for x in xs { if !p x { return false; } } true`). -/
def earlyReturnAllLoop {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if !p x then false else earlyReturnAllLoop p xs

theorem early_return_all_loop_equiv {α : Type} (xs : List α) (p : α → Bool) :
    earlyReturnAllLoop p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [earlyReturnAllLoop, List.all_cons, ih]
      cases p x <;> rfl

/-- Imperative early-return loop (`for x in xs { if p x { return true; } } false`). -/
def earlyReturnAnyLoop {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => if p x then true else earlyReturnAnyLoop p xs

theorem early_return_any_loop_equiv {α : Type} (xs : List α) (p : α → Bool) :
    earlyReturnAnyLoop p xs = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [earlyReturnAnyLoop, List.any_cons, ih]
      cases p x <;> rfl

/-! ## 6. E-Graph Equivalence Closure & `VeinRules` Soundness -/

/-- Equivalence and congruence closure generated by a rewrite rule set `rules`
    over `Term`, modeling `AlgoEGraph` union-find + hashcons congruence rebuilding. -/
inductive EGraphEquiv (rules : {τ : Ty} → Term τ → Term τ → Prop) :
    {τ : Ty} → Term τ → Term τ → Prop where
  | rule : ∀ {τ : Ty} {t₁ t₂ : Term τ},
      rules t₁ t₂ → EGraphEquiv rules t₁ t₂
  | refl : ∀ {τ : Ty} (t : Term τ),
      EGraphEquiv rules t t
  | symm : ∀ {τ : Ty} {t₁ t₂ : Term τ},
      EGraphEquiv rules t₁ t₂ → EGraphEquiv rules t₂ t₁
  | trans : ∀ {τ : Ty} {t₁ t₂ t₃ : Term τ},
      EGraphEquiv rules t₁ t₂ → EGraphEquiv rules t₂ t₃ → EGraphEquiv rules t₁ t₃
  | cong_unary : ∀ {α β : Ty} (op : UnaryOp α β) {a₁ a₂ : Term α},
      EGraphEquiv rules a₁ a₂ →
      EGraphEquiv rules (.unary op a₁) (.unary op a₂)
  | cong_binary : ∀ {α β γ : Ty} (op : BinOp α β γ) {a₁ a₂ : Term α} {b₁ b₂ : Term β},
      EGraphEquiv rules a₁ a₂ →
      EGraphEquiv rules b₁ b₂ →
      EGraphEquiv rules (.binary op a₁ b₁) (.binary op a₂ b₂)
  | cong_ite : ∀ {α : Ty} {c₁ c₂ : Term .bool} {t₁ t₂ e₁ e₂ : Term α},
      EGraphEquiv rules c₁ c₂ →
      EGraphEquiv rules t₁ t₂ →
      EGraphEquiv rules e₁ e₂ →
      EGraphEquiv rules (.ite c₁ t₁ e₁) (.ite c₂ t₂ e₂)
  | cong_litSome : ∀ {α : Ty} {a₁ a₂ : Term α},
      EGraphEquiv rules a₁ a₂ →
      EGraphEquiv rules (.litSome a₁) (.litSome a₂)
  | cong_iterAll : ∀ {α : Ty} {xs₁ xs₂ : Term (.list α)} (b : Nat) {p₁ p₂ : Term .bool},
      EGraphEquiv rules xs₁ xs₂ →
      EGraphEquiv rules p₁ p₂ →
      EGraphEquiv rules (.iterAll xs₁ b p₁) (.iterAll xs₂ b p₂)
  | cong_iterAny : ∀ {α : Ty} {xs₁ xs₂ : Term (.list α)} (b : Nat) {p₁ p₂ : Term .bool},
      EGraphEquiv rules xs₁ xs₂ →
      EGraphEquiv rules p₁ p₂ →
      EGraphEquiv rules (.iterAny xs₁ b p₁) (.iterAny xs₂ b p₂)
  | cong_iterFold : ∀ {α β : Ty} {xs₁ xs₂ : Term (.list α)} {i₁ i₂ : Term β}
      (acc item : Nat) {body₁ body₂ : Term β},
      EGraphEquiv rules xs₁ xs₂ →
      EGraphEquiv rules i₁ i₂ →
      EGraphEquiv rules body₁ body₂ →
      EGraphEquiv rules (.iterFold xs₁ i₁ acc item body₁) (.iterFold xs₂ i₂ acc item body₂)
  | cong_optMatch : ∀ {α β : Ty} {o₁ o₂ : Term (.opt α)} (b : Nat)
      {s₁ s₂ n₁ n₂ : Term β},
      EGraphEquiv rules o₁ o₂ →
      EGraphEquiv rules s₁ s₂ →
      EGraphEquiv rules n₁ n₂ →
      EGraphEquiv rules (.optMatch o₁ b s₁ n₁) (.optMatch o₂ b s₂ n₂)
  | cong_optIsSomeAnd : ∀ {α : Ty} {o₁ o₂ : Term (.opt α)} (b : Nat) {p₁ p₂ : Term .bool},
      EGraphEquiv rules o₁ o₂ →
      EGraphEquiv rules p₁ p₂ →
      EGraphEquiv rules (.optIsSomeAnd o₁ b p₁) (.optIsSomeAnd o₂ b p₂)
  | cong_excMatchOk : ∀ {ε α β : Ty} {e₁ e₂ : Term (.exc ε α)} (b : Nat)
      {ok₁ ok₂ err₁ err₂ : Term β},
      EGraphEquiv rules e₁ e₂ →
      EGraphEquiv rules ok₁ ok₂ →
      EGraphEquiv rules err₁ err₂ →
      EGraphEquiv rules (.excMatchOk e₁ b ok₁ err₁) (.excMatchOk e₂ b ok₂ err₂)

private theorem list_all_congr_fn {α : Type} (xs : List α) {p₁ p₂ : α → Bool}
    (hp : ∀ x, p₁ x = p₂ x) : xs.all p₁ = xs.all p₂ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.all_cons, hp x, ih]

private theorem list_any_congr_fn {α : Type} (xs : List α) {p₁ p₂ : α → Bool}
    (hp : ∀ x, p₁ x = p₂ x) : xs.any p₁ = xs.any p₂ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.any_cons, hp x, ih]

private theorem list_foldl_congr_fn {α β : Type} (xs : List α) (init : β) {f₁ f₂ : β → α → β}
    (hf : ∀ a x, f₁ a x = f₂ a x) : xs.foldl f₁ init = xs.foldl f₂ init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, hf init x]
      exact ih (f₂ init x)

/-- **E-Graph Equivalence Closure Soundness Meta-Theorem**:
    If every base rewrite rule in `rules` preserves `eval env` for all environments `env`,
    then the full equivalence and congruence closure `EGraphEquiv rules` preserves `eval env`. -/
theorem egraph_closure_sound
    (rules : {τ : Ty} → Term τ → Term τ → Prop)
    (hSound : ∀ {τ : Ty} (l r : Term τ), rules l r → ∀ env, eval env l = eval env r)
    {τ : Ty} {t₁ t₂ : Term τ}
    (hEq : EGraphEquiv rules t₁ t₂) :
    ∀ env, eval env t₁ = eval env t₂ := by
  induction hEq with
  | rule hRule =>
      exact hSound _ _ hRule
  | refl _ =>
      intro _; rfl
  | symm _ ih =>
      intro env; exact (ih env).symm
  | trans _ _ ih₁ ih₂ =>
      intro env; exact (ih₁ env).trans (ih₂ env)
  | cong_unary op _ ih =>
      intro env; simp only [eval, ih env]
  | cong_binary op _ _ ih₁ ih₂ =>
      intro env; simp only [eval, ih₁ env, ih₂ env]
  | cong_ite _ _ _ ihc iht ihe =>
      intro env; simp only [eval, ihc env, iht env, ihe env]
  | cong_litSome _ ih =>
      intro env; simp only [eval, ih env]
  | cong_iterAll b _ _ ihxs ihp =>
      intro env
      simp only [eval, ihxs env]
      exact list_all_congr_fn _ (fun x => ihp (env.set _ b x))
  | cong_iterAny b _ _ ihxs ihp =>
      intro env
      simp only [eval, ihxs env]
      exact list_any_congr_fn _ (fun x => ihp (env.set _ b x))
  | cong_iterFold acc item _ _ _ ihxs ihi ihbody =>
      intro env
      simp only [eval, ihxs env, ihi env]
      exact list_foldl_congr_fn _ _ (fun a x => ihbody ((env.set _ acc a).set _ item x))
  | cong_optMatch b _ _ _ iho ihs ihn =>
      intro env
      simp only [eval, iho env]
      cases eval env _ with
      | none => exact ihn env
      | some v => exact ihs (env.set _ b v)
  | cong_optIsSomeAnd b _ _ iho ihp =>
      intro env
      simp only [eval, iho env]
      cases eval env _ with
      | none => rfl
      | some v => exact ihp (env.set _ b v)
  | cong_excMatchOk b _ _ _ ihe ihok iherr =>
      intro env
      simp only [eval, ihe env]
      cases eval env _ with
      | ok v => exact ihok (env.set _ b v)
      | error _ => exact iherr env

/-- Concrete rewrite relation combining every algebraic rewrite rule in Vein's
    `crates/vein-core/src/algo_equiv.rs` e-graph and lowering passes. -/
inductive VeinRules : {τ : Ty} → Term τ → Term τ → Prop where
  -- Boolean laws (1..19)
  | demorgan_and (a b : Term .bool) :
      VeinRules (.unary .boolNot (.binary .and a b))
                (.binary .or (.unary .boolNot a) (.unary .boolNot b))
  | demorgan_or (a b : Term .bool) :
      VeinRules (.unary .boolNot (.binary .or a b))
                (.binary .and (.unary .boolNot a) (.unary .boolNot b))
  | double_neg (a : Term .bool) :
      VeinRules (.unary .boolNot (.unary .boolNot a)) a
  | not_true :
      VeinRules (.unary .boolNot (.litBool true)) (.litBool false)
  | not_false :
      VeinRules (.unary .boolNot (.litBool false)) (.litBool true)
  | and_comm (a b : Term .bool) :
      VeinRules (.binary .and a b) (.binary .and b a)
  | or_comm (a b : Term .bool) :
      VeinRules (.binary .or a b) (.binary .or b a)
  | and_assoc (a b c : Term .bool) :
      VeinRules (.binary .and (.binary .and a b) c) (.binary .and a (.binary .and b c))
  | or_assoc (a b c : Term .bool) :
      VeinRules (.binary .or (.binary .or a b) c) (.binary .or a (.binary .or b c))
  | and_true_right (a : Term .bool) :
      VeinRules (.binary .and a (.litBool true)) a
  | and_true_left (a : Term .bool) :
      VeinRules (.binary .and (.litBool true) a) a
  | and_false_right (a : Term .bool) :
      VeinRules (.binary .and a (.litBool false)) (.litBool false)
  | and_false_left (a : Term .bool) :
      VeinRules (.binary .and (.litBool false) a) (.litBool false)
  | or_false_right (a : Term .bool) :
      VeinRules (.binary .or a (.litBool false)) a
  | or_false_left (a : Term .bool) :
      VeinRules (.binary .or (.litBool false) a) a
  | or_true_right (a : Term .bool) :
      VeinRules (.binary .or a (.litBool true)) (.litBool true)
  | or_true_left (a : Term .bool) :
      VeinRules (.binary .or (.litBool true) a) (.litBool true)
  | and_absorb_or (a b : Term .bool) :
      VeinRules (.binary .and a (.binary .or a b)) a
  | or_absorb_and (a b : Term .bool) :
      VeinRules (.binary .or a (.binary .and a b)) a
  -- `if` elimination, inversion, and guard laws (20..26)
  | if_bool_elim (c : Term .bool) :
      VeinRules (.ite c (.litBool true) (.litBool false)) c
  | if_bool_neg (c : Term .bool) :
      VeinRules (.ite c (.litBool false) (.litBool true)) (.unary .boolNot c)
  | if_cond_invert {α : Ty} (c : Term .bool) (t e : Term α) :
      VeinRules (.ite (.unary .boolNot c) t e) (.ite c e t)
  | if_then_true_eq_or (c e : Term .bool) :
      VeinRules (.ite c (.litBool true) e) (.binary .or c e)
  | if_else_false_eq_and (c t : Term .bool) :
      VeinRules (.ite c t (.litBool false)) (.binary .and c t)
  | if_same_branches {α : Ty} (c : Term .bool) (t : Term α) :
      VeinRules (.ite c t t) t
  | guard_return_false (c tail : Term .bool) :
      VeinRules (.ite c (.litBool false) tail) (.binary .and (.unary .boolNot c) tail)
  -- Polymorphic equality / inequality laws (27..30)
  | eq_comm {τ : Ty} (a b : Term τ) :
      VeinRules (.binary .eq a b) (.binary .eq b a)
  | ne_comm {τ : Ty} (a b : Term τ) :
      VeinRules (.binary .ne a b) (.binary .ne b a)
  | not_eq {τ : Ty} (a b : Term τ) :
      VeinRules (.unary .boolNot (.binary .eq a b)) (.binary .ne a b)
  | not_ne {τ : Ty} (a b : Term τ) :
      VeinRules (.unary .boolNot (.binary .ne a b)) (.binary .eq a b)
  -- ASCII lower-hex canonicalization (31)
  | ascii_lower_hex (b : Term .u8) :
      VeinRules (.binary .and (.unary .isAsciiHexDigit b)
                              (.unary .boolNot (.unary .isAsciiUppercase b)))
                (.unary .isAsciiLowerHex b)
  -- Wrapping `UInt64` / `BitVec 64` arithmetic, bitwise, comparison, min/max laws (32..60)
  | add_comm_u64 (a b : Term .u64) :
      VeinRules (.binary .addU64 a b) (.binary .addU64 b a)
  | add_assoc_u64 (a b c : Term .u64) :
      VeinRules (.binary .addU64 (.binary .addU64 a b) c)
                (.binary .addU64 a (.binary .addU64 b c))
  | add_zero_u64 (a : Term .u64) :
      VeinRules (.binary .addU64 a (.litU64 0)) a
  | mul_comm_u64 (a b : Term .u64) :
      VeinRules (.binary .mulU64 a b) (.binary .mulU64 b a)
  | mul_assoc_u64 (a b c : Term .u64) :
      VeinRules (.binary .mulU64 (.binary .mulU64 a b) c)
                (.binary .mulU64 a (.binary .mulU64 b c))
  | mul_one_u64 (a : Term .u64) :
      VeinRules (.binary .mulU64 a (.litU64 1)) a
  | mul_zero_u64 (a : Term .u64) :
      VeinRules (.binary .mulU64 a (.litU64 0)) (.litU64 0)
  | sub_self_u64 (a : Term .u64) :
      VeinRules (.binary .subU64 a a) (.litU64 0)
  | xor_comm_u64 (a b : Term .u64) :
      VeinRules (.binary .bitXorU64 a b) (.binary .bitXorU64 b a)
  | xor_assoc_u64 (a b c : Term .u64) :
      VeinRules (.binary .bitXorU64 (.binary .bitXorU64 a b) c)
                (.binary .bitXorU64 a (.binary .bitXorU64 b c))
  | xor_self_u64 (a : Term .u64) :
      VeinRules (.binary .bitXorU64 a a) (.litU64 0)
  | xor_zero_u64 (a : Term .u64) :
      VeinRules (.binary .bitXorU64 a (.litU64 0)) a
  | and_comm_u64 (a b : Term .u64) :
      VeinRules (.binary .bitAndU64 a b) (.binary .bitAndU64 b a)
  | and_assoc_u64 (a b c : Term .u64) :
      VeinRules (.binary .bitAndU64 (.binary .bitAndU64 a b) c)
                (.binary .bitAndU64 a (.binary .bitAndU64 b c))
  | and_self_u64 (a : Term .u64) :
      VeinRules (.binary .bitAndU64 a a) a
  | or_comm_u64 (a b : Term .u64) :
      VeinRules (.binary .bitOrU64 a b) (.binary .bitOrU64 b a)
  | or_assoc_u64 (a b c : Term .u64) :
      VeinRules (.binary .bitOrU64 (.binary .bitOrU64 a b) c)
                (.binary .bitOrU64 a (.binary .bitOrU64 b c))
  | or_self_u64 (a : Term .u64) :
      VeinRules (.binary .bitOrU64 a a) a
  | mask_complement_partition_u64 (n m : Term .u64) :
      VeinRules (.binary .bitOrU64 (.binary .bitAndU64 n m)
                                   (.binary .bitAndU64 n (.unary .bitNotU64 m))) n
  | cmp_flip_lt_gt_u64 (a b : Term .u64) :
      VeinRules (.binary .ltU64 a b) (.binary .gtU64 b a)
  | cmp_flip_le_ge_u64 (a b : Term .u64) :
      VeinRules (.binary .leU64 a b) (.binary .geU64 b a)
  | not_lt_iff_ge_u64 (a b : Term .u64) :
      VeinRules (.unary .boolNot (.binary .ltU64 a b)) (.binary .geU64 a b)
  | not_le_iff_gt_u64 (a b : Term .u64) :
      VeinRules (.unary .boolNot (.binary .leU64 a b)) (.binary .gtU64 a b)
  | not_gt_iff_le_u64 (a b : Term .u64) :
      VeinRules (.unary .boolNot (.binary .gtU64 a b)) (.binary .leU64 a b)
  | not_ge_iff_lt_u64 (a b : Term .u64) :
      VeinRules (.unary .boolNot (.binary .geU64 a b)) (.binary .ltU64 a b)
  | min_iff_ite_u64 (a b : Term .u64) :
      VeinRules (.binary .minU64 a b) (.ite (.binary .leU64 a b) a b)
  | max_iff_ite_u64 (a b : Term .u64) :
      VeinRules (.binary .maxU64 a b) (.ite (.binary .leU64 a b) b a)
  | min_comm_u64 (a b : Term .u64) :
      VeinRules (.binary .minU64 a b) (.binary .minU64 b a)
  | max_comm_u64 (a b : Term .u64) :
      VeinRules (.binary .maxU64 a b) (.binary .maxU64 b a)
  -- Signed `Int64` wrapping arithmetic & comparison laws (61..72)
  | add_comm_i64 (a b : Term .i64) :
      VeinRules (.binary .addI64 a b) (.binary .addI64 b a)
  | add_assoc_i64 (a b c : Term .i64) :
      VeinRules (.binary .addI64 (.binary .addI64 a b) c)
                (.binary .addI64 a (.binary .addI64 b c))
  | add_zero_i64 (a : Term .i64) :
      VeinRules (.binary .addI64 a (.litI64 0)) a
  | mul_comm_i64 (a b : Term .i64) :
      VeinRules (.binary .mulI64 a b) (.binary .mulI64 b a)
  | mul_one_i64 (a : Term .i64) :
      VeinRules (.binary .mulI64 a (.litI64 1)) a
  | sub_self_i64 (a : Term .i64) :
      VeinRules (.binary .subI64 a a) (.litI64 0)
  | cmp_flip_lt_gt_i64 (a b : Term .i64) :
      VeinRules (.binary .ltI64 a b) (.binary .gtI64 b a)
  | cmp_flip_le_ge_i64 (a b : Term .i64) :
      VeinRules (.binary .leI64 a b) (.binary .geI64 b a)
  | not_lt_iff_ge_i64 (a b : Term .i64) :
      VeinRules (.unary .boolNot (.binary .ltI64 a b)) (.binary .geI64 a b)
  | not_le_iff_gt_i64 (a b : Term .i64) :
      VeinRules (.unary .boolNot (.binary .leI64 a b)) (.binary .gtI64 a b)
  | not_gt_iff_le_i64 (a b : Term .i64) :
      VeinRules (.unary .boolNot (.binary .gtI64 a b)) (.binary .leI64 a b)
  | not_ge_iff_lt_i64 (a b : Term .i64) :
      VeinRules (.unary .boolNot (.binary .geI64 a b)) (.binary .ltI64 a b)
  -- `Option` & `Except` (`Result`) laws (73..78)
  | opt_is_some_not_is_none {α : Ty} (o : Term (.opt α)) :
      VeinRules (.unary .optIsSome o) (.unary .boolNot (.unary .optIsNone o))
  | opt_unwrap_or_eq_match {α : Ty} (o : Term (.opt α)) (b : Nat) (d : Term α) :
      VeinRules (.binary .optUnwrapOr o d) (.optMatch o b (.var α b) d)
  | opt_is_some_and_eq_match {α : Ty} (o : Term (.opt α)) (b : Nat) (pred : Term .bool) :
      VeinRules (.optIsSomeAnd o b pred) (.optMatch o b pred (.litBool false))
  | exc_is_ok_not_is_err {ε α : Ty} (e : Term (.exc ε α)) :
      VeinRules (.unary .excIsOk e) (.unary .boolNot (.unary .excIsErr e))
  | exc_ok_eq_match {ε α : Ty} (e : Term (.exc ε α)) (b : Nat) :
      VeinRules (.unary .excOk e) (.excMatchOk e b (.litSome (.var α b)) .litNone)
  | exc_unwrap_or_eq_match {ε α : Ty} (e : Term (.exc ε α)) (b : Nat) (d : Term α) :
      VeinRules (.binary .excUnwrapOr e d) (.excMatchOk e b (.var α b) d)
  -- `List` / Iterator duality & fold laws (79..81)
  | iter_not_any_not_eq_all {α : Ty} (xs : Term (.list α)) (b : Nat) (pred : Term .bool) :
      VeinRules (.unary .boolNot (.iterAny xs b (.unary .boolNot pred)))
                (.iterAll xs b pred)
  | iter_not_all_not_eq_any {α : Ty} (xs : Term (.list α)) (b : Nat) (pred : Term .bool) :
      VeinRules (.unary .boolNot (.iterAll xs b (.unary .boolNot pred)))
                (.iterAny xs b pred)
  | iter_fold_append {α β : Ty} (xs ys : Term (.list α)) (init : Term β)
      (acc item : Nat) (body : Term β) :
      VeinRules (.iterFold (.binary .listAppend xs ys) init acc item body)
                (.iterFold ys (.iterFold xs init acc item body) acc item body)

/-- Every base rewrite rule in `VeinRules` is semantically sound under `eval`. -/
theorem vein_rules_sound {τ : Ty} (l r : Term τ) (h : VeinRules l r) :
    ∀ env, eval env l = eval env r := by
  intro env
  cases h with
  | demorgan_and a b => exact demorgan_and (eval env a) (eval env b)
  | demorgan_or a b => exact demorgan_or (eval env a) (eval env b)
  | double_neg a => exact double_neg (eval env a)
  | not_true => rfl
  | not_false => rfl
  | and_comm a b => exact and_comm (eval env a) (eval env b)
  | or_comm a b => exact or_comm (eval env a) (eval env b)
  | and_assoc a b c => exact and_assoc (eval env a) (eval env b) (eval env c)
  | or_assoc a b c => exact or_assoc (eval env a) (eval env b) (eval env c)
  | and_true_right a => exact and_true_right (eval env a)
  | and_true_left a => exact and_true_left (eval env a)
  | and_false_right a => exact and_false_right (eval env a)
  | and_false_left a => exact and_false_left (eval env a)
  | or_false_right a => exact or_false_right (eval env a)
  | or_false_left a => exact or_false_left (eval env a)
  | or_true_right a => exact or_true_right (eval env a)
  | or_true_left a => exact or_true_left (eval env a)
  | and_absorb_or a b => exact and_absorb_or (eval env a) (eval env b)
  | or_absorb_and a b => exact or_absorb_and (eval env a) (eval env b)
  | if_bool_elim c => exact if_bool_elim (eval env c)
  | if_bool_neg c => exact if_bool_neg (eval env c)
  | if_cond_invert c t e => exact if_cond_invert (eval env c) (eval env t) (eval env e)
  | if_then_true_eq_or c e => exact if_then_true_eq_or (eval env c) (eval env e)
  | if_else_false_eq_and c t => exact if_else_false_eq_and (eval env c) (eval env t)
  | if_same_branches c => exact if_same_branches (eval env c) (eval env r)
  | guard_return_false c tail => exact guard_return_false_eq_and_not (eval env c) (eval env tail)
  | eq_comm a b => exact ty_beq_comm _ (eval env a) (eval env b)
  | ne_comm a b =>
      simp only [eval, evalBin, ty_beq_comm _ (eval env a) (eval env b)]
  | not_eq a b => rfl
  | not_ne a b => exact double_neg (Ty.beq _ (eval env a) (eval env b))
  | ascii_lower_hex b => exact ascii_lower_hex_equiv (eval env b)
  | add_comm_u64 a b => exact add_comm_u64 (eval env a) (eval env b)
  | add_assoc_u64 a b c => exact add_assoc_u64 (eval env a) (eval env b) (eval env c)
  | add_zero_u64 a => exact add_zero_u64 (eval env a)
  | mul_comm_u64 a b => exact mul_comm_u64 (eval env a) (eval env b)
  | mul_assoc_u64 a b c => exact mul_assoc_u64 (eval env a) (eval env b) (eval env c)
  | mul_one_u64 a => exact mul_one_u64 (eval env a)
  | mul_zero_u64 a => exact mul_zero_u64 (eval env a)
  | sub_self_u64 a => exact sub_self_u64 (eval env a)
  | xor_comm_u64 a b => exact xor_comm_u64 (eval env a) (eval env b)
  | xor_assoc_u64 a b c => exact xor_assoc_u64 (eval env a) (eval env b) (eval env c)
  | xor_self_u64 a => exact xor_self_u64 (eval env a)
  | xor_zero_u64 a => exact xor_zero_u64 (eval env a)
  | and_comm_u64 a b => exact and_comm_u64 (eval env a) (eval env b)
  | and_assoc_u64 a b c => exact and_assoc_u64 (eval env a) (eval env b) (eval env c)
  | and_self_u64 a => exact and_self_u64 (eval env a)
  | or_comm_u64 a b => exact or_comm_u64 (eval env a) (eval env b)
  | or_assoc_u64 a b c => exact or_assoc_u64 (eval env a) (eval env b) (eval env c)
  | or_self_u64 a => exact or_self_u64 (eval env a)
  | mask_complement_partition_u64 n m => exact mask_complement_partition_u64 (eval env n) (eval env m)
  | cmp_flip_lt_gt_u64 a b => exact cmp_flip_lt_gt_u64 (eval env a) (eval env b)
  | cmp_flip_le_ge_u64 a b => exact cmp_flip_le_ge_u64 (eval env a) (eval env b)
  | not_lt_iff_ge_u64 a b => exact not_lt_iff_ge_u64 (eval env a) (eval env b)
  | not_le_iff_gt_u64 a b => exact not_le_iff_gt_u64 (eval env a) (eval env b)
  | not_gt_iff_le_u64 a b => exact not_gt_iff_le_u64 (eval env a) (eval env b)
  | not_ge_iff_lt_u64 a b => exact not_ge_iff_lt_u64 (eval env a) (eval env b)
  | min_iff_ite_u64 a b =>
      simp only [eval, evalBin, min_iff_ite_u64]
      by_cases hle : eval env a ≤ eval env b <;> simp [hle]
  | max_iff_ite_u64 a b =>
      simp only [eval, evalBin, max_iff_ite_u64]
      by_cases hle : eval env a ≤ eval env b <;> simp [hle]
  | min_comm_u64 a b => exact min_comm_u64 (eval env a) (eval env b)
  | max_comm_u64 a b => exact max_comm_u64 (eval env a) (eval env b)
  | add_comm_i64 a b => exact add_comm_i64 (eval env a) (eval env b)
  | add_assoc_i64 a b c => exact add_assoc_i64 (eval env a) (eval env b) (eval env c)
  | add_zero_i64 a => exact add_zero_i64 (eval env a)
  | mul_comm_i64 a b => exact mul_comm_i64 (eval env a) (eval env b)
  | mul_one_i64 a => exact mul_one_i64 (eval env a)
  | sub_self_i64 a => exact sub_self_i64 (eval env a)
  | cmp_flip_lt_gt_i64 a b => exact cmp_flip_lt_gt_i64 (eval env a) (eval env b)
  | cmp_flip_le_ge_i64 a b => exact cmp_flip_le_ge_i64 (eval env a) (eval env b)
  | not_lt_iff_ge_i64 a b => exact not_lt_iff_ge_i64 (eval env a) (eval env b)
  | not_le_iff_gt_i64 a b => exact not_le_iff_gt_i64 (eval env a) (eval env b)
  | not_gt_iff_le_i64 a b => exact not_gt_iff_le_i64 (eval env a) (eval env b)
  | not_ge_iff_lt_i64 a b => exact not_ge_iff_lt_i64 (eval env a) (eval env b)
  | opt_is_some_not_is_none o => exact option_is_some_not_is_none (eval env o)
  | opt_unwrap_or_eq_match o b d =>
      simp only [eval, evalBin]
      cases eval env o with
      | none => rfl
      | some v => exact (Env.set_same env _ b v).symm
  | opt_is_some_and_eq_match o b pred => rfl
  | exc_is_ok_not_is_err e => exact except_is_ok_not_is_err (eval env e)
  | exc_ok_eq_match e b =>
      simp only [eval, evalUnary]
      cases eval env e with
      | error _ => rfl
      | ok v => simp [Except.toOption, Env.set_same]
  | exc_unwrap_or_eq_match e b d =>
      simp only [eval, evalBin, exceptUnwrapOr]
      cases eval env e with
      | error _ => rfl
      | ok v => exact (Env.set_same env _ b v).symm
  | iter_not_any_not_eq_all xs b pred =>
      simp only [eval, evalUnary]
      exact not_any_not_eq_all (eval env xs) (fun x => eval (env.set _ b x) pred)
  | iter_not_all_not_eq_any xs b pred =>
      simp only [eval, evalUnary]
      exact not_all_not_eq_any (eval env xs) (fun x => eval (env.set _ b x) pred)
  | iter_fold_append xs ys init acc item body =>
      simp only [eval, evalBin]
      exact foldl_append _ (eval env init) (eval env xs) (eval env ys)

/-- **Main Soundness Theorem for Vein's E-Graph**:
    Any two terms merged into the same e-class by `EGraphEquiv VeinRules`
    denote identical values in every typed environment `env`. -/
theorem vein_egraph_sound {τ : Ty} {t₁ t₂ : Term τ}
    (hEq : EGraphEquiv VeinRules t₁ t₂) :
    ∀ env, eval env t₁ = eval env t₂ :=
  egraph_closure_sound VeinRules (fun l r h => vein_rules_sound l r h) hEq

/-! ## 7. End-to-End Multi-Step E-Graph Saturation Derivations -/

/-- Multi-step derivation inside `EGraphEquiv VeinRules`:
    `!(x < lo || x > hi)  ≡  (x ≥ lo && x ≤ hi)`. -/
theorem egraph_range_demorgan_u64 (x lo hi : Term .u64) :
    EGraphEquiv VeinRules
      (.unary .boolNot (.binary .or (.binary .ltU64 x lo) (.binary .gtU64 x hi)))
      (.binary .and (.binary .geU64 x lo) (.binary .leU64 x hi)) :=
  .trans
    (.rule (.demorgan_or (.binary .ltU64 x lo) (.binary .gtU64 x hi)))
    (.cong_binary .and
      (.rule (.not_lt_iff_ge_u64 x lo))
      (.rule (.not_gt_iff_le_u64 x hi)))

/-- Semantic soundness of the multi-step range De Morgan e-graph derivation. -/
theorem egraph_range_demorgan_u64_sound (x lo hi : Term .u64) :
    ∀ env,
      eval env (.unary .boolNot (.binary .or (.binary .ltU64 x lo) (.binary .gtU64 x hi))) =
      eval env (.binary .and (.binary .geU64 x lo) (.binary .leU64 x hi)) :=
  vein_egraph_sound (egraph_range_demorgan_u64 x lo hi)

/-- Multi-step derivation inside `EGraphEquiv VeinRules`:
    `!xs.any(|b| !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))  ≡  xs.all(|b| is_ascii_lower_hex(b))`. -/
theorem egraph_hex_all_any_equiv (xs : Term (.list .u8)) (b : Nat) :
    EGraphEquiv VeinRules
      (.unary .boolNot
        (.iterAny xs b
          (.unary .boolNot
            (.binary .and
              (.unary .isAsciiHexDigit (.var .u8 b))
              (.unary .boolNot (.unary .isAsciiUppercase (.var .u8 b)))))))
      (.iterAll xs b (.unary .isAsciiLowerHex (.var .u8 b))) :=
  .trans
    (.rule (.iter_not_any_not_eq_all xs b _))
    (.cong_iterAll b (.refl xs) (.rule (.ascii_lower_hex (.var .u8 b))))

/-- Semantic soundness of the multi-step lower-hex iterator duality derivation. -/
theorem egraph_hex_all_any_equiv_sound (xs : Term (.list .u8)) (b : Nat) :
    ∀ env,
      eval env
        (.unary .boolNot
          (.iterAny xs b
            (.unary .boolNot
              (.binary .and
                (.unary .isAsciiHexDigit (.var .u8 b))
                (.unary .boolNot (.unary .isAsciiUppercase (.var .u8 b))))))) =
      eval env (.iterAll xs b (.unary .isAsciiLowerHex (.var .u8 b))) :=
  vein_egraph_sound (egraph_hex_all_any_equiv xs b)

end VeinAlgoEquivSound
