/-!
# Machine-Verified Formal Proofs of Vein's Edit-Applier Safety, Bisection Rollback & Soundness-Scanner Completeness

Standalone Lean 4.36.0 development (zero `sorry`, zero `admit`, zero custom `axiom`,
zero external Mathlib dependencies) formalizing two critical trust boundaries of
`OnixResearch/vein`:

## Part A — Byte-Addressed Edit Applier & Bisection Rollback Safety
Models `crates/vein-core/src/extract/edits.rs` (`apply_file_edits`) and
`crates/vein-cli/src/runner.rs` (`settle` / snapshot rollback):
1. `apply_empty`: empty edit list is the identity on the buffer.
2. `apply_single_exact`: single well-formed span edit splices
   `buf.take e.start ++ e.replacement ++ buf.drop e.endPos`.
3. `apply_length_exact`: exact output length equals
   `buf.length - sumDeleted edits + sumInserted edits`.
4. `apply_preserves_prefix` & `apply_preserves_suffix`: bytes strictly before the first
   edit and strictly after the last edit are preserved verbatim.
5. `apply_reverse_eq_forward`, `apply_disjoint_commutes`, `sort_canonical_perm_invariant`:
   applying disjoint span edits in reverse byte order (as in `edits.rs`) produces the
   exact same buffer as the forward slice-and-concatenation specification, disjoint edits
   commute with offset adjustment, and canonical sorting makes application permutation-invariant.
6. `snapshot_rollback_lossless` & `multi_file_rollback_lossless`: restoring the pre-edit
   snapshot on verification failure recovers the original buffer(s) bit-for-bit.
7. `bisect_terminates_and_keeps_valid`: optimistic batch verification with recursive
   half-splitting terminates structurally, preserves the verifier invariant across all
   accepted edits, uses exactly 1 verification call when all edits pass together, keeps
   every good edit for independent per-action verifiers, and makes at most `2 * n - 1` calls.

## Part B — Lean Soundness-Scanner Completeness
Models `crates/vein-core/src/extract/lean_proof.rs` (`scan_lean_unsound_tokens` and
`check_lean_proof_soundness`) with all 6 lexer modes (`normal`, `lineComment`,
`blockComment depth`, `stringLit`, `rawString hashes`, `guillemet`):
1. `scanner_catches_top_level_unsound`: zero false negatives for top-level occurrences of
   `"sorry"`, `"admit"`, `"axiom"`, and `"sorryAx"` (plus `scanner_catches_sorryAx_even_after_dot`).
2. `scanner_ignores_line_comment`: `-- ... \n` emits zero unsound tokens and returns to `normal`.
3. `scanner_ignores_nested_block_comment`: arbitrarily nested balanced `/- ... /- ... -/ ... -/`
   comments emit zero unsound tokens and return cleanly to `normal`.
4. `scanner_ignores_string_literal`: `"..."` string literals with `\"` / `\\` escapes emit
   zero unsound tokens and return cleanly to `normal`.
5. `check_soundness_rejects_new_occurrence` & `check_soundness_accepts_iff_no_new_occurrence`:
   any key `(token, trimmedLine)` whose count increases from `before` to `after` causes
   `checkSoundness (some before) after = false`.
-/

namespace VeinEditsAndScanner

/-! ==========================================================================
    PART A: Byte-Addressed Edit Applier & Bisection Rollback Safety
    ========================================================================== -/

/-- A byte/element-addressed replacement of the half-open span `[start, endPos)`
    with `replacement`. -/
structure SpanEdit (α : Type u) where
  start : Nat
  endPos : Nat
  replacement : List α
deriving DecidableEq, Repr

/-- A span edit is well-formed for a buffer of length `n` iff `0 ≤ start ≤ endPos ≤ n`. -/
def WellFormed {α : Type u} (n : Nat) (e : SpanEdit α) : Prop :=
  e.start ≤ e.endPos ∧ e.endPos ≤ n

/-- Every span edit in `edits` is well-formed for buffer length `n`. -/
def AllWellFormed {α : Type u} (n : Nat) (edits : List (SpanEdit α)) : Prop :=
  ∀ e ∈ edits, WellFormed n e

/-- Adjacent span edits are sorted and non-overlapping: `e₁.endPos ≤ e₂.start`. -/
def SortedDisjoint {α : Type u} : List (SpanEdit α) → Prop
  | [] => True
  | [_] => True
  | e₁ :: e₂ :: rest => e₁.endPos ≤ e₂.start ∧ SortedDisjoint (e₂ :: rest)

/-- `cursor` is at or before the start of the first edit (trivially true when empty). -/
def HeadGe {α : Type u} (cursor : Nat) : List (SpanEdit α) → Prop
  | [] => True
  | e :: _ => cursor ≤ e.start

/-- Half-open slice `[lo, hi)` of `buf`. -/
def sliceRange {α : Type u} (buf : List α) (lo hi : Nat) : List α :=
  (buf.drop lo).take (hi - lo)

/-- Apply a single span edit directly to `buf` (matching Rust `String::replace_range`). -/
def applyOne {α : Type u} (buf : List α) (e : SpanEdit α) : List α :=
  buf.take e.start ++ e.replacement ++ buf.drop e.endPos

/-- Forward slice-and-concatenation specification starting from byte cursor `cursor`. -/
def applyForwardFrom {α : Type u} (buf : List α) (cursor : Nat) : List (SpanEdit α) → List α
  | [] => buf.drop cursor
  | e :: rest =>
      sliceRange buf cursor e.start ++ e.replacement ++ applyForwardFrom buf e.endPos rest

/-- Canonical forward specification of applying sorted disjoint span edits to `buf`. -/
def applySortedEdits {α : Type u} (buf : List α) (edits : List (SpanEdit α)) : List α :=
  applyForwardFrom buf 0 edits

/-- Reverse-order iterative span replacement (applying the highest-offset edit first,
    exactly matching `edits.rs::apply_file_edits`). -/
def applyReverse {α : Type u} (buf : List α) : List (SpanEdit α) → List α
  | [] => buf
  | e :: rest => applyOne (applyReverse buf rest) e

/-- Total number of elements removed across `edits`. -/
def sumDeleted {α : Type u} : List (SpanEdit α) → Nat
  | [] => 0
  | e :: rest => (e.endPos - e.start) + sumDeleted rest

/-- Total number of elements inserted across `edits`. -/
def sumInserted {α : Type u} : List (SpanEdit α) → Nat
  | [] => 0
  | e :: rest => e.replacement.length + sumInserted rest

/-! ### Helper Lemmas on Lists, Slices, and SortedDisjoint -/

private theorem sliceRange_zero {α : Type u} (buf : List α) (hi : Nat) :
    sliceRange buf 0 hi = buf.take hi := by
  simp [sliceRange]

private theorem sliceRange_length {α : Type u} (buf : List α) (lo hi : Nat)
    (hLoHi : lo ≤ hi) (hHi : hi ≤ buf.length) :
    (sliceRange buf lo hi).length = hi - lo := by
  simp [sliceRange, List.length_take, List.length_drop]
  omega

private theorem sliceRange_append_drop {α : Type u} (buf : List α) (lo hi : Nat)
    (hLoHi : lo ≤ hi) :
    sliceRange buf lo hi ++ buf.drop hi = buf.drop lo := by
  unfold sliceRange
  have hDrop : buf.drop hi = (buf.drop lo).drop (hi - lo) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hDrop, List.take_append_drop]

private theorem drop_sliceRange {α : Type u} (buf : List α) (a b c : Nat)
    (hAB : a ≤ b) (hBC : b ≤ c) :
    (sliceRange buf a c).drop (b - a) = sliceRange buf b c := by
  unfold sliceRange
  rw [List.drop_take, List.drop_drop]
  have h1 : a + (b - a) = b := by omega
  have h2 : (c - a) - (b - a) = c - b := by omega
  rw [h1, h2]

private theorem sortedDisjoint_tail {α : Type u} {e : SpanEdit α} {rest : List (SpanEdit α)}
    (h : SortedDisjoint (e :: rest)) : SortedDisjoint rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2

private theorem sortedDisjoint_headGe {α : Type u} {e : SpanEdit α} {rest : List (SpanEdit α)}
    (h : SortedDisjoint (e :: rest)) : HeadGe e.endPos rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.1

private theorem headGe_zero {α : Type u} (edits : List (SpanEdit α)) : HeadGe 0 edits := by
  cases edits with
  | nil => trivial
  | cons _ _ => exact Nat.zero_le _

private theorem allWellFormed_tail {α : Type u} {n : Nat} {e : SpanEdit α}
    {rest : List (SpanEdit α)} (h : AllWellFormed n (e :: rest)) :
    AllWellFormed n rest :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem sortedDisjoint_lower_bound {α : Type u} {n : Nat} :
    ∀ {edits : List (SpanEdit α)} {cursor : Nat},
      SortedDisjoint edits →
      AllWellFormed n edits →
      HeadGe cursor edits →
      ∀ e ∈ edits, cursor ≤ e.start
  | [], _, _, _, _, _, hMem => nomatch hMem
  | e₁ :: rest, cursor, hSD, hWF, hCur, e, hMem => by
      simp only [List.mem_cons] at hMem
      cases hMem with
      | inl hEq => subst hEq; exact hCur
      | inr hIn =>
          cases rest with
          | nil => nomatch hIn
          | cons e₂ rs =>
              have hCur1 : cursor ≤ e₁.start := hCur
              have hWF1 : e₁.start ≤ e₁.endPos := (hWF e₁ (List.mem_cons_self ..)).1
              have hCur2 : HeadGe cursor (e₂ :: rs) := by
                have h12 : e₁.endPos ≤ e₂.start := hSD.1
                change cursor ≤ e₂.start
                omega
              exact sortedDisjoint_lower_bound hSD.2 (allWellFormed_tail hWF) hCur2 e hIn

/-! ### Theorem A.1: `apply_empty` -/

/-- Applying an empty list of span edits returns the buffer unchanged. -/
theorem apply_empty {α : Type u} (buf : List α) :
    applySortedEdits buf [] = buf := by
  simp [applySortedEdits, applyForwardFrom]

/-! ### Theorem A.2: `apply_single_exact` -/

/-- Applying a single well-formed span edit splices prefix, replacement, and suffix verbatim. -/
theorem apply_single_exact {α : Type u} (buf : List α) (e : SpanEdit α)
    (_hOrder : e.start ≤ e.endPos) (_hBound : e.endPos ≤ buf.length) :
    applySortedEdits buf [e] = buf.take e.start ++ e.replacement ++ buf.drop e.endPos := by
  simp [applySortedEdits, applyForwardFrom, sliceRange]

/-! ### Theorem A.3: `apply_length_exact` -/

private theorem sumDeleted_le_tail {α : Type u} (n : Nat) :
    ∀ {edits : List (SpanEdit α)} {cursor : Nat},
      SortedDisjoint edits →
      AllWellFormed n edits →
      cursor ≤ n →
      HeadGe cursor edits →
      sumDeleted edits ≤ n - cursor
  | [], _, _, _, _, _ => by simp [sumDeleted]
  | e :: rest, cursor, hSD, hWF, hCurLe, hHead => by
      have hWFe : WellFormed n e := hWF e (List.mem_cons_self ..)
      have ih := sumDeleted_le_tail n (sortedDisjoint_tail hSD) (allWellFormed_tail hWF)
        hWFe.2 (sortedDisjoint_headGe hSD)
      simp only [sumDeleted]
      have hStart : cursor ≤ e.start := hHead
      have h1 : e.start ≤ e.endPos := hWFe.1
      have h2 : e.endPos ≤ n := hWFe.2
      omega

/-- The total deleted byte count of sorted disjoint well-formed edits never exceeds `buf.length`. -/
theorem sumDeleted_le_length {α : Type u} (buf : List α) (edits : List (SpanEdit α))
    (hSD : SortedDisjoint edits) (hWF : AllWellFormed buf.length edits) :
    sumDeleted edits ≤ buf.length := by
  have h := sumDeleted_le_tail buf.length hSD hWF (Nat.zero_le _) (headGe_zero edits)
  simpa using h

private theorem applyForwardFrom_length {α : Type u} (buf : List α) :
    ∀ {edits : List (SpanEdit α)} {cursor : Nat},
      SortedDisjoint edits →
      AllWellFormed buf.length edits →
      cursor ≤ buf.length →
      HeadGe cursor edits →
      (applyForwardFrom buf cursor edits).length + sumDeleted edits =
        (buf.length - cursor) + sumInserted edits
  | [], cursor, _, _, _, _ => by
      simp [applyForwardFrom, sumDeleted, sumInserted, List.length_drop]
  | e :: rest, cursor, hSD, hWF, hCurLe, hHead => by
      have hWFe : WellFormed buf.length e := hWF e (List.mem_cons_self ..)
      have ih := applyForwardFrom_length buf (sortedDisjoint_tail hSD) (allWellFormed_tail hWF)
        hWFe.2 (sortedDisjoint_headGe hSD)
      have hStart : cursor ≤ e.start := hHead
      have hSliceLen : (sliceRange buf cursor e.start).length = e.start - cursor :=
        sliceRange_length buf cursor e.start hStart (Nat.le_trans hWFe.1 hWFe.2)
      simp only [applyForwardFrom, List.length_append, hSliceLen, sumDeleted, sumInserted]
      have h1 : e.start ≤ e.endPos := hWFe.1
      have h2 : e.endPos ≤ buf.length := hWFe.2
      omega

/-- Additive form of the exact length invariant. -/
theorem apply_length_add_eq {α : Type u} (buf : List α) (edits : List (SpanEdit α))
    (hSD : SortedDisjoint edits) (hWF : AllWellFormed buf.length edits) :
    (applySortedEdits buf edits).length + sumDeleted edits =
      buf.length + sumInserted edits := by
  have h := applyForwardFrom_length buf hSD hWF (Nat.zero_le _) (headGe_zero edits)
  simpa [applySortedEdits] using h

/-- Exact output length formula: `buf.length - sumDeleted edits + sumInserted edits`. -/
theorem apply_length_exact {α : Type u} (buf : List α) (edits : List (SpanEdit α))
    (hSD : SortedDisjoint edits) (hWF : AllWellFormed buf.length edits) :
    (applySortedEdits buf edits).length =
      buf.length - sumDeleted edits + sumInserted edits := by
  have hAdd := apply_length_add_eq buf edits hSD hWF
  have hDel := sumDeleted_le_length buf edits hSD hWF
  omega

/-! ### Theorem A.4: `apply_preserves_prefix` & `apply_preserves_suffix` -/

/-- Bytes strictly before any offset `p` preceding all edits are preserved verbatim. -/
theorem apply_preserves_prefix {α : Type u} (buf : List α) (edits : List (SpanEdit α)) (p : Nat)
    (_hSD : SortedDisjoint edits) (hWF : AllWellFormed buf.length edits)
    (hPre : ∀ e ∈ edits, p ≤ e.start) :
    (applySortedEdits buf edits).take p = buf.take p := by
  cases edits with
  | nil => simp [applySortedEdits, applyForwardFrom]
  | cons e rest =>
      have hPe : p ≤ e.start := hPre e (List.mem_cons_self ..)
      have hWFe : WellFormed buf.length e := hWF e (List.mem_cons_self ..)
      have hTakeLen : (buf.take e.start).length = e.start := by
        rw [List.length_take]
        have := hWFe.1; have := hWFe.2
        omega
      simp only [applySortedEdits, applyForwardFrom, sliceRange_zero, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_take]
      have hMin : min p e.start = p := by omega
      rw [hMin]

/-- Corollary: bytes before the first edit's `start` are preserved verbatim. -/
theorem apply_preserves_prefix_head {α : Type u} (buf : List α) (e : SpanEdit α)
    (rest : List (SpanEdit α)) (hSD : SortedDisjoint (e :: rest))
    (hWF : AllWellFormed buf.length (e :: rest)) :
    (applySortedEdits buf (e :: rest)).take e.start = buf.take e.start := by
  apply apply_preserves_prefix buf (e :: rest) e.start hSD hWF
  exact sortedDisjoint_lower_bound hSD hWF (Nat.le_refl _)

private theorem applyForwardFrom_suffix_decomp {α : Type u} (buf : List α) (p : Nat)
    (hP : p ≤ buf.length) :
    ∀ {edits : List (SpanEdit α)} {cursor : Nat},
      SortedDisjoint edits →
      AllWellFormed buf.length edits →
      cursor ≤ p →
      HeadGe cursor edits →
      (∀ e ∈ edits, e.endPos ≤ p) →
      ∃ pre : List α,
        applyForwardFrom buf cursor edits = pre ++ buf.drop p ∧
        pre.length + sumDeleted edits = (p - cursor) + sumInserted edits
  | [], cursor, _, _, hCurP, _, _ => by
      refine ⟨sliceRange buf cursor p, ?_, ?_⟩
      · simp [applyForwardFrom, sliceRange_append_drop buf cursor p hCurP]
      · simp [sumDeleted, sumInserted, sliceRange_length buf cursor p hCurP hP]
  | e :: rest, cursor, hSD, hWF, hCurP, hHead, hAllEnd => by
      have hWFe : WellFormed buf.length e := hWF e (List.mem_cons_self ..)
      have hEndP : e.endPos ≤ p := hAllEnd e (List.mem_cons_self ..)
      have hRestEnd : ∀ x ∈ rest, x.endPos ≤ p :=
        fun x hx => hAllEnd x (List.mem_cons_of_mem _ hx)
      obtain ⟨preRest, hEqRest, hLenRest⟩ :=
        applyForwardFrom_suffix_decomp buf p hP (sortedDisjoint_tail hSD)
          (allWellFormed_tail hWF) hEndP (sortedDisjoint_headGe hSD) hRestEnd
      refine ⟨sliceRange buf cursor e.start ++ e.replacement ++ preRest, ?_, ?_⟩
      · simp only [applyForwardFrom, hEqRest, List.append_assoc]
      · have hStart : cursor ≤ e.start := hHead
        have hSliceLen : (sliceRange buf cursor e.start).length = e.start - cursor :=
          sliceRange_length buf cursor e.start hStart (Nat.le_trans hWFe.1 hWFe.2)
        simp only [List.length_append, hSliceLen, sumDeleted, sumInserted]
        have h1 : e.start ≤ e.endPos := hWFe.1
        omega

/-- Bytes at or after any offset `p` following all edits are preserved verbatim as a suffix. -/
theorem apply_preserves_suffix {α : Type u} (buf : List α) (edits : List (SpanEdit α)) (p : Nat)
    (hSD : SortedDisjoint edits) (hWF : AllWellFormed buf.length edits)
    (hP : p ≤ buf.length) (hAllEnd : ∀ e ∈ edits, e.endPos ≤ p) :
    ∃ pre : List α,
      applySortedEdits buf edits = pre ++ buf.drop p ∧
      pre.length = p - sumDeleted edits + sumInserted edits := by
  obtain ⟨pre, hEq, hLen⟩ :=
    applyForwardFrom_suffix_decomp buf p hP hSD hWF (Nat.zero_le _) (headGe_zero edits) hAllEnd
  have hDelP : sumDeleted edits ≤ p := by
    have hWFp : AllWellFormed p edits := fun e he => ⟨(hWF e he).1, hAllEnd e he⟩
    have h := sumDeleted_le_tail p hSD hWFp (Nat.zero_le _) (headGe_zero edits)
    simpa using h
  refine ⟨pre, hEq, ?_⟩
  omega

/-- Explicit `drop` form of `apply_preserves_suffix`. -/
theorem apply_preserves_suffix_drop {α : Type u} (buf : List α) (edits : List (SpanEdit α))
    (p : Nat) (hSD : SortedDisjoint edits) (hWF : AllWellFormed buf.length edits)
    (hP : p ≤ buf.length) (hAllEnd : ∀ e ∈ edits, e.endPos ≤ p) :
    (applySortedEdits buf edits).drop
      ((applySortedEdits buf edits).length - (buf.length - p)) = buf.drop p := by
  obtain ⟨pre, hEq, _⟩ := apply_preserves_suffix buf edits p hSD hWF hP hAllEnd
  rw [hEq, List.length_append, List.length_drop]
  have hSub : pre.length + (buf.length - p) - (buf.length - p) = pre.length := by omega
  rw [hSub, List.drop_left]

/-! ### Theorem A.5: `apply_reverse_eq_forward`, `apply_disjoint_commutes`, `sort_canonical_perm_invariant` -/

private theorem drop_applyForwardFrom_of_le {α : Type u} (buf : List α)
    (edits : List (SpanEdit α)) (k : Nat)
    (hWF : AllWellFormed buf.length edits)
    (hLe : HeadGe k edits) :
    (applyForwardFrom buf 0 edits).drop k = applyForwardFrom buf k edits := by
  cases edits with
  | nil => simp [applyForwardFrom]
  | cons e rest =>
      have hWFe : WellFormed buf.length e := hWF e (List.mem_cons_self ..)
      have hKe : k ≤ e.start := hLe
      have hTakeLen : (buf.take e.start).length = e.start := by
        rw [List.length_take]
        have := hWFe.1; have := hWFe.2
        omega
      simp only [applyForwardFrom, sliceRange_zero, List.append_assoc]
      rw [List.drop_append_of_le_length (by omega)]
      congr 1
      have hSlice : (buf.take e.start).drop k = sliceRange buf k e.start := by
        rw [← sliceRange_zero buf e.start]
        have hDrop := drop_sliceRange buf 0 k e.start (Nat.zero_le _) hKe
        simpa using hDrop
      exact hSlice

/-- Core equivalence theorem: applying sorted disjoint span edits in reverse byte order
    (as implemented in `edits.rs::apply_file_edits`) yields the EXACT same buffer as the
    forward slice-and-concatenation specification. -/
theorem apply_reverse_eq_forward {α : Type u} (buf : List α) :
    ∀ (edits : List (SpanEdit α)),
      SortedDisjoint edits →
      AllWellFormed buf.length edits →
      applyReverse buf edits = applySortedEdits buf edits
  | [], _, _ => by simp [applyReverse, applySortedEdits, applyForwardFrom]
  | e :: rest, hSD, hWF => by
      have hWFe : WellFormed buf.length e := hWF e (List.mem_cons_self ..)
      have hSD_rest : SortedDisjoint rest := sortedDisjoint_tail hSD
      have hWF_rest : AllWellFormed buf.length rest := allWellFormed_tail hWF
      have ih := apply_reverse_eq_forward buf rest hSD_rest hWF_rest
      have hRestHead : HeadGe e.endPos rest := sortedDisjoint_headGe hSD
      have hStartLeRest : ∀ x ∈ rest, e.start ≤ x.start := by
        intro x hx
        have hEndLe := sortedDisjoint_lower_bound hSD_rest hWF_rest hRestHead x hx
        exact Nat.le_trans hWFe.1 hEndLe
      have hTake : (applySortedEdits buf rest).take e.start = buf.take e.start :=
        apply_preserves_prefix buf rest e.start hSD_rest hWF_rest hStartLeRest
      have hDrop : (applySortedEdits buf rest).drop e.endPos = applyForwardFrom buf e.endPos rest :=
        drop_applyForwardFrom_of_le buf rest e.endPos hWF_rest hRestHead
      rw [applyReverse, ih, applyOne, hTake, hDrop]
      simp [applySortedEdits, applyForwardFrom, sliceRange_zero]

/-- Adjust a later edit `e₂` (`e₁.endPos ≤ e₂.start`) for the byte delta introduced by
    applying `e₁` first. -/
def shiftEditAfter {α : Type u} (e₁ e₂ : SpanEdit α) : SpanEdit α :=
  { start := e₂.start - (e₁.endPos - e₁.start) + e₁.replacement.length
    endPos := e₂.endPos - (e₁.endPos - e₁.start) + e₁.replacement.length
    replacement := e₂.replacement }

/-- Disjoint edits commute cleanly: applying `e₂` then `e₁` (reverse order) equals the
    forward specification `applySortedEdits buf [e₁, e₂]`, AND equals applying `e₁` first
    followed by the offset-shifted `e₂`. -/
theorem apply_disjoint_commutes {α : Type u} (buf : List α) (e₁ e₂ : SpanEdit α)
    (hWF₁ : WellFormed buf.length e₁) (hWF₂ : WellFormed buf.length e₂)
    (hDisj : e₁.endPos ≤ e₂.start) :
    applyOne (applyOne buf e₂) e₁ = applySortedEdits buf [e₁, e₂] ∧
    applyOne (applyOne buf e₁) (shiftEditAfter e₁ e₂) = applyOne (applyOne buf e₂) e₁ := by
  have hSD : SortedDisjoint [e₁, e₂] := ⟨hDisj, trivial⟩
  have hWF : AllWellFormed buf.length [e₁, e₂] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    cases he with
    | inl h => subst h; exact hWF₁
    | inr h => subst h; exact hWF₂
  have hRev : applyOne (applyOne buf e₂) e₁ = applySortedEdits buf [e₁, e₂] := by
    simpa [applyReverse] using apply_reverse_eq_forward buf [e₁, e₂] hSD hWF
  refine ⟨hRev, ?_⟩
  rw [hRev]
  have hPreLen : (buf.take e₁.start ++ e₁.replacement).length = e₁.start + e₁.replacement.length := by
    rw [List.length_append, List.length_take]
    have := hWF₁.1; have := hWF₁.2
    omega
  have hShiftStart :
      (shiftEditAfter e₁ e₂).start =
        (buf.take e₁.start ++ e₁.replacement).length + (e₂.start - e₁.endPos) := by
    simp only [shiftEditAfter, hPreLen]
    have := hWF₁.1
    omega
  have hShiftEnd :
      (shiftEditAfter e₁ e₂).endPos =
        (buf.take e₁.start ++ e₁.replacement).length + (e₂.endPos - e₁.endPos) := by
    simp only [shiftEditAfter, hPreLen]
    have := hWF₁.1; have := hWF₂.1
    omega
  have hTakeShift :
      (applyOne buf e₁).take (shiftEditAfter e₁ e₂).start =
        buf.take e₁.start ++ e₁.replacement ++ sliceRange buf e₁.endPos e₂.start := by
    unfold applyOne
    rw [hShiftStart, List.take_append]
    have hGe : (buf.take e₁.start ++ e₁.replacement).length ≤
        (buf.take e₁.start ++ e₁.replacement).length + (e₂.start - e₁.endPos) := Nat.le_add_right ..
    rw [List.take_of_length_le hGe]
    have hSub :
        (buf.take e₁.start ++ e₁.replacement).length + (e₂.start - e₁.endPos) -
          (buf.take e₁.start ++ e₁.replacement).length = e₂.start - e₁.endPos := by omega
    rw [hSub]
    rfl
  have hDropShift :
      (applyOne buf e₁).drop (shiftEditAfter e₁ e₂).endPos = buf.drop e₂.endPos := by
    unfold applyOne
    rw [hShiftEnd, List.drop_append]
    have hGe : (buf.take e₁.start ++ e₁.replacement).length ≤
        (buf.take e₁.start ++ e₁.replacement).length + (e₂.endPos - e₁.endPos) := Nat.le_add_right ..
    rw [List.drop_eq_nil_of_le hGe, List.nil_append]
    have hSub :
        (buf.take e₁.start ++ e₁.replacement).length + (e₂.endPos - e₁.endPos) -
          (buf.take e₁.start ++ e₁.replacement).length = e₂.endPos - e₁.endPos := by omega
    rw [hSub, List.drop_drop]
    congr 1
    have := hWF₂.1
    omega
  have hRep : (shiftEditAfter e₁ e₂).replacement = e₂.replacement := rfl
  rw [applyOne, hTakeShift, hDropShift, hRep]
  simp only [applySortedEdits, applyForwardFrom, sliceRange_zero, List.append_assoc]

/-! ### Canonical Sorting & Permutation Invariance -/

/-- Insert an edit into a list sorted by ascending `start` offset. -/
def insertEdit {α : Type u} (e : SpanEdit α) : List (SpanEdit α) → List (SpanEdit α)
  | [] => [e]
  | x :: xs => if e.start ≤ x.start then e :: x :: xs else x :: insertEdit e xs

/-- Canonical insertion sort of span edits by ascending `start` offset. -/
def sortEdits {α : Type u} : List (SpanEdit α) → List (SpanEdit α)
  | [] => []
  | e :: rest => insertEdit e (sortEdits rest)

/-- Pairwise ascending `start` ordering. -/
def SortedByStart {α : Type u} : List (SpanEdit α) → Prop :=
  List.Pairwise (fun a b => a.start ≤ b.start)

private theorem insertEdit_perm {α : Type u} (e : SpanEdit α) :
    ∀ (xs : List (SpanEdit α)), List.Perm (insertEdit e xs) (e :: xs)
  | [] => List.Perm.refl _
  | x :: xs => by
      simp only [insertEdit]
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons x (insertEdit_perm e xs)).trans (List.Perm.swap e x xs)

/-- `sortEdits` always produces a permutation of its input. -/
theorem sortEdits_perm {α : Type u} :
    ∀ (xs : List (SpanEdit α)), List.Perm (sortEdits xs) xs
  | [] => List.Perm.refl _
  | e :: rest =>
      (insertEdit_perm e (sortEdits rest)).trans (List.Perm.cons e (sortEdits_perm rest))

private theorem insertEdit_sorted {α : Type u} (e : SpanEdit α) :
    ∀ {xs : List (SpanEdit α)}, SortedByStart xs → SortedByStart (insertEdit e xs)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, hS => by
      simp only [insertEdit]
      split
      · rename_i hLe
        rw [SortedByStart, List.pairwise_cons] at hS ⊢
        refine ⟨?_, List.pairwise_cons.mpr hS⟩
        intro y hy
        simp only [List.mem_cons] at hy
        cases hy with
        | inl hEq => subst hEq; exact hLe
        | inr hIn => exact Nat.le_trans hLe (hS.1 y hIn)
      · rename_i hGt
        rw [SortedByStart, List.pairwise_cons] at hS ⊢
        refine ⟨?_, insertEdit_sorted e hS.2⟩
        intro y hy
        have hMem : y ∈ e :: xs := (insertEdit_perm e xs).subset hy
        simp only [List.mem_cons] at hMem
        cases hMem with
        | inl hEq => subst hEq; omega
        | inr hIn => exact hS.1 y hIn

/-- `sortEdits` always produces a list sorted by ascending `start`. -/
theorem sortEdits_sorted {α : Type u} :
    ∀ (xs : List (SpanEdit α)), SortedByStart (sortEdits xs)
  | [] => List.Pairwise.nil
  | e :: rest => insertEdit_sorted e (sortEdits_sorted rest)

private theorem pairwise_strict_perm_eq {α : Type u} :
    ∀ {l₁ l₂ : List (SpanEdit α)},
      List.Pairwise (fun a b => a.start < b.start) l₁ →
      List.Pairwise (fun a b => a.start < b.start) l₂ →
      List.Perm l₁ l₂ →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hP => by
      have hLen := hP.length_eq
      simp at hLen
  | _ :: _, [], _, _, hP => by
      have hLen := hP.length_eq
      simp at hLen
  | a :: as, b :: bs, h1, h2, hP => by
      have haIn : a ∈ b :: bs := hP.subset (List.mem_cons_self ..)
      have hbIn : b ∈ a :: as := hP.symm.subset (List.mem_cons_self ..)
      simp only [List.mem_cons] at haIn hbIn
      have hEq : a = b := by
        cases haIn with
        | inl h => exact h
        | inr haBs =>
            cases hbIn with
            | inl h => exact h.symm
            | inr hbAs =>
                have h1lt : a.start < b.start := (List.pairwise_cons.mp h1).1 b hbAs
                have h2lt : b.start < a.start := (List.pairwise_cons.mp h2).1 a haBs
                omega
      subst hEq
      have hRestPerm : List.Perm as bs := List.Perm.cons_inv hP
      have hTailEq := pairwise_strict_perm_eq
        (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 hRestPerm
      rw [hTailEq]

private theorem sortedByStart_distinct_to_strict {α : Type u} :
    ∀ {xs : List (SpanEdit α)},
      SortedByStart xs →
      xs.Pairwise (fun a b => a.start ≠ b.start) →
      xs.Pairwise (fun a b => a.start < b.start)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hS, hNe => by
      rw [SortedByStart, List.pairwise_cons] at hS
      rw [List.pairwise_cons] at hNe ⊢
      refine ⟨fun y hy => ?_, sortedByStart_distinct_to_strict hS.2 hNe.2⟩
      have hLe := hS.1 y hy
      have hN := hNe.1 y hy
      omega

private theorem pairwise_ne_perm {α : Type u} {l₁ l₂ : List (SpanEdit α)}
    (hNe : l₁.Pairwise (fun a b => a.start ≠ b.start)) (hP : List.Perm l₁ l₂) :
    l₂.Pairwise (fun a b => a.start ≠ b.start) :=
  (List.Perm.pairwise_iff (fun {_ _} h => Ne.symm h) hP).mp hNe

/-- Two permutations of edits with distinct `start` positions sort to the exact same
    canonical list, and therefore produce identical buffers under both `applySortedEdits`
    and `applyReverse`. -/
theorem sort_canonical_perm_invariant {α : Type u} (buf : List α)
    (edits₁ edits₂ : List (SpanEdit α))
    (hPerm : List.Perm edits₁ edits₂)
    (hDistinct : edits₁.Pairwise (fun a b => a.start ≠ b.start)) :
    sortEdits edits₁ = sortEdits edits₂ ∧
    applySortedEdits buf (sortEdits edits₁) = applySortedEdits buf (sortEdits edits₂) ∧
    applyReverse buf (sortEdits edits₁) = applyReverse buf (sortEdits edits₂) := by
  have hPermSorted : List.Perm (sortEdits edits₁) (sortEdits edits₂) :=
    (sortEdits_perm edits₁).trans (hPerm.trans (sortEdits_perm edits₂).symm)
  have hNe1 : (sortEdits edits₁).Pairwise (fun a b => a.start ≠ b.start) :=
    pairwise_ne_perm hDistinct (sortEdits_perm edits₁).symm
  have hNe2 : (sortEdits edits₂).Pairwise (fun a b => a.start ≠ b.start) :=
    pairwise_ne_perm hNe1 hPermSorted
  have hStrict1 := sortedByStart_distinct_to_strict (sortEdits_sorted edits₁) hNe1
  have hStrict2 := sortedByStart_distinct_to_strict (sortEdits_sorted edits₂) hNe2
  have hEq : sortEdits edits₁ = sortEdits edits₂ :=
    pairwise_strict_perm_eq hStrict1 hStrict2 hPermSorted
  exact ⟨hEq, by rw [hEq], by rw [hEq]⟩

/-! ### Theorem A.6: `snapshot_rollback_lossless` & `multi_file_rollback_lossless` -/

/-- Transactional single-file edit application: snapshot `orig`, apply `edits`, verify,
    and roll back to `orig` verbatim if verification fails. -/
def applyWithRollback {α : Type u} (orig : List α) (edits : List (SpanEdit α))
    (verify : List α → Bool) : List α × Bool :=
  let snapshot := orig
  let candidate := applySortedEdits orig edits
  if verify candidate then (candidate, true) else (snapshot, false)

/-- Snapshotting `orig` before `applySortedEdits` and restoring on verification failure
    recovers `orig` bit-for-bit. -/
theorem snapshot_rollback_lossless {α : Type u} (orig : List α) (edits : List (SpanEdit α))
    (verify : List α → Bool)
    (hFail : verify (applySortedEdits orig edits) = false) :
    applyWithRollback orig edits verify = (orig, false) := by
  simp [applyWithRollback, hFail]

/-- Multi-file disk store modeled as a total map from file keys to optional byte buffers. -/
abbrev FileStore (K : Type u) (α : Type v) := K → Option (List α)

/-- Capture pre-write snapshots for a list of touched keys. -/
def captureSnapshot {K : Type u} {α : Type v} (store : FileStore K α) (keys : List K) :
    List (K × Option (List α)) :=
  keys.map (fun k => (k, store k))

/-- Restore every key recorded in `snap` back into `store`. -/
def restoreSnapshot {K : Type u} {α : Type v} [DecidableEq K]
    (store : FileStore K α) : List (K × Option (List α)) → FileStore K α
  | [] => store
  | (k, val) :: rest =>
      let restored := restoreSnapshot store rest
      fun q => if q = k then val else restored q

private theorem restoreSnapshot_mem {K : Type u} {α : Type v} [DecidableEq K]
    (orig mutated : FileStore K α) :
    ∀ (keys : List K) (q : K),
      q ∈ keys →
      restoreSnapshot mutated (captureSnapshot orig keys) q = orig q
  | [], _, hMem => nomatch hMem
  | k :: rest, q, hMem => by
      simp only [captureSnapshot, List.map_cons, restoreSnapshot]
      by_cases hq : q = k
      · subst hq; simp
      · simp only [hq, ↓reduceIte]
        simp only [List.mem_cons] at hMem
        cases hMem with
        | inl hEq => exact absurd hEq hq
        | inr hIn => exact restoreSnapshot_mem orig mutated rest q hIn

private theorem restoreSnapshot_not_mem {K : Type u} {α : Type v} [DecidableEq K]
    (orig mutated : FileStore K α) :
    ∀ (keys : List K) (q : K),
      q ∉ keys →
      restoreSnapshot mutated (captureSnapshot orig keys) q = mutated q
  | [], _, _ => rfl
  | k :: rest, q, hNotMem => by
      simp only [List.mem_cons, not_or] at hNotMem
      simp only [captureSnapshot, List.map_cons, restoreSnapshot, hNotMem.1, ↓reduceIte]
      exact restoreSnapshot_not_mem orig mutated rest q hNotMem.2

/-- Multi-file rollback losslessness: if every key mutated in `mutated` relative to `orig`
    was recorded in `touchedKeys`, restoring `captureSnapshot orig touchedKeys` recovers the
    entire filesystem `orig` bit-for-bit at every key. -/
theorem multi_file_rollback_lossless {K : Type u} {α : Type v} [DecidableEq K]
    (orig mutated : FileStore K α) (touchedKeys : List K)
    (hUntouched : ∀ q, q ∉ touchedKeys → mutated q = orig q) :
    ∀ q, restoreSnapshot mutated (captureSnapshot orig touchedKeys) q = orig q := by
  intro q
  by_cases hMem : q ∈ touchedKeys
  · exact restoreSnapshot_mem orig mutated touchedKeys q hMem
  · rw [restoreSnapshot_not_mem orig mutated touchedKeys q hMem, hUntouched q hMem]

/-! ### Theorem A.7: `bisect_terminates_and_keeps_valid` -/

/-- Optimistic batch verification with recursive half-splitting (directly modeling
    `crates/vein-cli/src/runner.rs::settle`). Returns `(finalAccepted, verifyCallCount)`.
    Terminates structurally on `group.length` (no `partial`, no fuel). -/
def bisectBatch {A : Type u} (verify : List A → Bool) (accepted group : List A) :
    List A × Nat :=
  match group with
  | [] => (accepted, 0)
  | [a] =>
      if verify (accepted ++ [a]) then (accepted ++ [a], 1) else (accepted, 1)
  | a :: b :: rest =>
      let full := a :: b :: rest
      if verify (accepted ++ full) then
        (accepted ++ full, 1)
      else
        let mid := full.length / 2
        let left := full.take mid
        let right := full.drop mid
        let res1 := bisectBatch verify accepted left
        let res2 := bisectBatch verify res1.1 right
        (res2.1, 1 + res1.2 + res2.2)
termination_by group.length
decreasing_by
  · simp; omega
  · simp; omega

/-- `bisectBatch` preserves the verifier invariant: if `accepted` passes verification,
    then the final accepted batch also passes verification. -/
theorem bisect_keeps_valid {A : Type u} (verify : List A → Bool) :
    ∀ (group accepted : List A),
      verify accepted = true →
      verify (bisectBatch verify accepted group).1 = true := by
  intro group
  induction hLen : group.length using Nat.strongRecOn generalizing group with
  | ind n ih =>
    intro accepted hAcc
    cases group with
    | nil =>
        simpa [bisectBatch] using hAcc
    | cons a tail =>
        cases tail with
        | nil =>
            simp only [bisectBatch]
            split
            · rename_i hOk; exact hOk
            · exact hAcc
        | cons b rest =>
            rw [bisectBatch]
            dsimp only
            split
            · rename_i hOk; exact hOk
            · dsimp only
              let full : List A := a :: b :: rest
              let mid : Nat := full.length / 2
              have hLeftLen : (full.take mid).length < n := by
                rw [← hLen, List.length_take]
                simp only [full, mid, List.length_cons]
                omega
              have hRightLen : (full.drop mid).length < n := by
                rw [← hLen, List.length_drop]
                simp only [full, mid, List.length_cons]
                omega
              have hAcc1 : verify (bisectBatch verify accepted (full.take mid)).1 = true :=
                ih _ hLeftLen (full.take mid) rfl accepted hAcc
              exact ih _ hRightLen (full.drop mid) rfl _ hAcc1

/-- Every edit added by `bisectBatch` is appended onto `accepted` and drawn from `group`. -/
theorem bisect_extends_from_group {A : Type u} (verify : List A → Bool) :
    ∀ (group accepted : List A),
      ∃ added : List A,
        (bisectBatch verify accepted group).1 = accepted ++ added ∧
        ∀ x ∈ added, x ∈ group := by
  intro group
  induction hLen : group.length using Nat.strongRecOn generalizing group with
  | ind n ih =>
    intro accepted
    cases group with
    | nil =>
        refine ⟨[], by simp [bisectBatch], fun _ h => nomatch h⟩
    | cons a tail =>
        cases tail with
        | nil =>
            simp only [bisectBatch]
            split
            · exact ⟨[a], rfl, fun _ hx => hx⟩
            · exact ⟨[], by simp, fun _ h => nomatch h⟩
        | cons b rest =>
            rw [bisectBatch]
            dsimp only
            split
            · exact ⟨a :: b :: rest, rfl, fun _ hx => hx⟩
            · dsimp only
              let full : List A := a :: b :: rest
              let mid : Nat := full.length / 2
              have hLeftLen : (full.take mid).length < n := by
                rw [← hLen, List.length_take]
                simp only [full, mid, List.length_cons]
                omega
              have hRightLen : (full.drop mid).length < n := by
                rw [← hLen, List.length_drop]
                simp only [full, mid, List.length_cons]
                omega
              obtain ⟨add1, hEq1, hMem1⟩ := ih _ hLeftLen (full.take mid) rfl accepted
              obtain ⟨add2, hEq2, hMem2⟩ := ih _ hRightLen (full.drop mid) rfl
                (bisectBatch verify accepted (full.take mid)).1
              refine ⟨add1 ++ add2, ?_, ?_⟩
              · rw [hEq2, hEq1, List.append_assoc]
              · intro x hx
                rw [List.mem_append] at hx
                have hSplit : full = full.take mid ++ full.drop mid :=
                  (List.take_append_drop mid full).symm
                change x ∈ full
                rw [hSplit, List.mem_append]
                cases hx with
                | inl h1 => exact Or.inl (hMem1 x h1)
                | inr h2 => exact Or.inr (hMem2 x h2)

/-- Optimistic fast-path: if `group` is non-empty and passes verification as a batch,
    `bisectBatch` accepts all edits in **exactly 1** verification call. -/
theorem bisect_all_valid_single_call {A : Type u} (verify : List A → Bool)
    (accepted group : List A) (hNonEmpty : group ≠ [])
    (hValid : verify (accepted ++ group) = true) :
    bisectBatch verify accepted group = (accepted ++ group, 1) := by
  cases group with
  | nil => exact absurd rfl hNonEmpty
  | cons a tail =>
      cases tail with
      | nil => simp [bisectBatch, hValid]
      | cons b rest => simp [bisectBatch, hValid]

/-- Tight verification call upper bound: at most `2 * group.length - 1` calls for non-empty batches. -/
theorem bisect_calls_le_two_sub_one {A : Type u} (verify : List A → Bool) :
    ∀ (group accepted : List A),
      group ≠ [] →
      (bisectBatch verify accepted group).2 ≤ 2 * group.length - 1 := by
  intro group
  induction hLen : group.length using Nat.strongRecOn generalizing group with
  | ind n ih =>
    intro accepted hNE
    cases group with
    | nil => exact absurd rfl hNE
    | cons a tail =>
        cases tail with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hLen
            subst hLen
            simp only [bisectBatch]
            split <;> simp
        | cons b rest =>
            rw [bisectBatch]
            dsimp only
            split
            · simp only [List.length_cons] at hLen
              omega
            · dsimp only
              let full : List A := a :: b :: rest
              let mid : Nat := full.length / 2
              have hFullLen : full.length = n := hLen
              have hLeftLen : (full.take mid).length < n := by
                rw [← hFullLen, List.length_take]
                simp only [full, mid, List.length_cons]
                omega
              have hRightLen : (full.drop mid).length < n := by
                rw [← hFullLen, List.length_drop]
                simp only [full, mid, List.length_cons]
                omega
              have hLeftNE : full.take mid ≠ [] := by
                intro hEmpty
                have h0 : (full.take mid).length = 0 := by rw [hEmpty]; rfl
                rw [List.length_take] at h0
                simp only [full, mid, List.length_cons] at h0
                omega
              have hRightNE : full.drop mid ≠ [] := by
                intro hEmpty
                have h0 : (full.drop mid).length = 0 := by rw [hEmpty]; rfl
                rw [List.length_drop] at h0
                simp only [full, mid, List.length_cons] at h0
                omega
              have hc1 := ih _ hLeftLen (full.take mid) rfl accepted hLeftNE
              have hc2 := ih _ hRightLen (full.drop mid) rfl
                (bisectBatch verify accepted (full.take mid)).1 hRightNE
              have hSumLen : (full.take mid).length + (full.drop mid).length = full.length := by
                rw [← List.length_append, List.take_append_drop]
              have hLPos : 1 ≤ (full.take mid).length := by
                rw [List.length_take]; simp only [full, mid, List.length_cons]; omega
              have hRPos : 1 ≤ (full.drop mid).length := by
                rw [List.length_drop]; simp only [full, mid, List.length_cons]; omega
              rw [← hFullLen]
              simp only [full, mid] at hc1 hc2 hSumLen hLPos hRPos ⊢
              omega

/-- Exact completeness for independent per-action verifiers (`verify s = s.all isGood`):
    `bisectBatch` keeps every valid edit and rolls back every invalid edit. -/
theorem bisect_exact_filter_of_all {A : Type u} (isGood : A → Bool) :
    ∀ (group accepted : List A),
      accepted.all isGood = true →
      (bisectBatch (fun s => s.all isGood) accepted group).1 =
        accepted ++ group.filter isGood := by
  intro group
  induction hLen : group.length using Nat.strongRecOn generalizing group with
  | ind n ih =>
    intro accepted hAcc
    cases group with
    | nil => simp [bisectBatch]
    | cons a tail =>
        cases tail with
        | nil =>
            simp only [bisectBatch, List.all_append, hAcc, Bool.true_and, List.all_cons,
              List.all_nil, Bool.and_true, List.filter_cons, List.filter_nil]
            cases isGood a <;> simp
        | cons b rest =>
            rw [bisectBatch]
            let full : List A := a :: b :: rest
            let mid : Nat := full.length / 2
            by_cases hAll : (accepted ++ full).all isGood = true
            · simp only [full] at hAll
              simp only [hAll, ↓reduceIte]
              have hFullAll : full.all isGood = true := by
                rw [List.all_append, hAcc, Bool.true_and] at hAll
                exact hAll
              have hFilt : full.filter isGood = full :=
                List.filter_eq_self.mpr (fun x hx => List.all_eq_true.mp hFullAll x hx)
              exact congrArg (accepted ++ ·) hFilt.symm
            · simp only [full] at hAll
              simp only [hAll, Bool.false_eq_true, ↓reduceIte]
              have hLeftLen : (full.take mid).length < n := by
                rw [← hLen, List.length_take]
                simp only [full, mid, List.length_cons]
                omega
              have hRightLen : (full.drop mid).length < n := by
                rw [← hLen, List.length_drop]
                simp only [full, mid, List.length_cons]
                omega
              have h1 := ih _ hLeftLen (full.take mid) rfl accepted hAcc
              have hAcc1 : (bisectBatch (fun s => s.all isGood) accepted (full.take mid)).1.all isGood = true :=
                bisect_keeps_valid (fun s => s.all isGood) (full.take mid) accepted hAcc
              have h2 := ih _ hRightLen (full.drop mid) rfl _ hAcc1
              change (bisectBatch (fun s => s.all isGood)
                (bisectBatch (fun s => s.all isGood) accepted (full.take mid)).1
                (full.drop mid)).1 = accepted ++ full.filter isGood
              rw [h2, h1, List.append_assoc, ← List.filter_append, List.take_append_drop]

/-- Combined bisection safety, single-call optimality, and termination guarantee. -/
theorem bisect_terminates_and_keeps_valid {A : Type u} (verify : List A → Bool)
    (accepted group : List A) (hAcc : verify accepted = true) :
    verify (bisectBatch verify accepted group).1 = true ∧
    (∃ added, (bisectBatch verify accepted group).1 = accepted ++ added ∧
      ∀ x ∈ added, x ∈ group) ∧
    (group ≠ [] → verify (accepted ++ group) = true →
      bisectBatch verify accepted group = (accepted ++ group, 1)) ∧
    (group ≠ [] → (bisectBatch verify accepted group).2 ≤ 2 * group.length - 1) :=
  ⟨bisect_keeps_valid verify group accepted hAcc,
   bisect_extends_from_group verify group accepted,
   fun hNE hOk => bisect_all_valid_single_call verify accepted group hNE hOk,
   fun hNE => bisect_calls_le_two_sub_one verify group accepted hNE⟩


/-! ==========================================================================
    PART B: Lean Soundness-Scanner Completeness (`check_lean_proof_soundness`)
    ========================================================================== -/

/-- Lexer modes of `lean_proof.rs::scan_lean_unsound_tokens`. -/
inductive ScanMode where
  | normal
  | lineComment
  | blockComment (depth : Nat)
  | stringLit
  | rawString (hashes : Nat)
  | guillemet
deriving DecidableEq, Repr

/-- Complete deterministic state of the Lean soundness lexer. -/
structure ScanState where
  mode : ScanMode
  line : Nat
  prevWasIdent : Bool
  lastChar : Option Char
deriving DecidableEq, Repr

/-- Initial lexer state at line 1 in `normal` mode. -/
def ScanState.init : ScanState :=
  { mode := .normal, line := 1, prevWasIdent := false, lastChar := none }

/-- Lean 4 identifier start character (`c.isAlpha || c == '_'`). -/
def isLeanIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

/-- Lean 4 identifier continuation character (`alnum | '_' | '\'' | '?' | '!'`). -/
def isLeanIdentContinue (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '?' || c == '!'

/-- The four forbidden soundness-breaking Lean tokens as character lists. -/
def sorryChars   : List Char := ['s', 'o', 'r', 'r', 'y']
def admitChars   : List Char := ['a', 'd', 'm', 'i', 't']
def axiomChars   : List Char := ['a', 'x', 'i', 'o', 'm']
def sorryAxChars : List Char := ['s', 'o', 'r', 'r', 'y', 'A', 'x']

/-- Proposition identifying the four forbidden unsound tokens. -/
def isUnsoundWord (w : List Char) : Prop :=
  w = sorryChars ∨ w = admitChars ∨ w = axiomChars ∨ w = sorryAxChars

/-- Decidable check whether identifier `w` is unsound given whether it was immediately
    preceded by `'.'` (`sorryAx` is always rejected; `sorry`/`admit`/`axiom` are rejected
    when not preceded by `'.'`, matching `lean_proof.rs` lines 783–789). -/
def isForbiddenIdent (w : List Char) (precededByDot : Bool) : Bool :=
  if w == sorryAxChars then true
  else if !precededByDot && (w == sorryChars || w == admitChars || w == axiomChars) then true
  else false

/-- Greedily split maximal leading `isLeanIdentContinue` characters. -/
def takeIdentContinue : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
      if isLeanIdentContinue c then
        let res := takeIdentContinue cs
        (c :: res.1, res.2)
      else
        ([], c :: cs)

private theorem takeIdentContinue_length_le :
    ∀ (cs : List Char), (takeIdentContinue cs).2.length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
      simp only [takeIdentContinue]
      split
      · have ih := takeIdentContinue_length_le cs
        simp only [List.length_cons]
        omega
      · exact Nat.le_refl _

/-- After `'r'` in `normal` mode with `!prevWasIdent`, check whether `cs` begins with
    `k` `'#'` characters followed immediately by `'"'`. If so, return `some (k, afterQuote)`. -/
def matchRawStringPrefix (hashes : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
      if c == '#' then matchRawStringPrefix (hashes + 1) cs
      else if c == '"' then some (hashes, cs)
      else none

private theorem matchRawStringPrefix_length_lt :
    ∀ (h : Nat) (cs : List Char) (k : Nat) (rest : List Char),
      matchRawStringPrefix h cs = some (k, rest) → rest.length < cs.length
  | _, [], _, _, hEq => nomatch hEq
  | h, c :: cs, k, rest, hEq => by
      simp only [matchRawStringPrefix] at hEq
      split at hEq
      · have ih := matchRawStringPrefix_length_lt (h + 1) cs k rest hEq
        simp only [List.length_cons]; omega
      · split at hEq
        · simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rw [← hEq.2]; simp
        · exact nomatch hEq

/-- Inside `rawString hashes`, after seeing `'"'`, check whether `cs` starts with `hashes`
    consecutive `'#'` characters. If so, return `some afterHashes`. -/
def matchRawClose : Nat → List Char → Option (List Char)
  | 0, cs => some cs
  | _ + 1, [] => none
  | n + 1, c :: cs => if c == '#' then matchRawClose n cs else none

private theorem matchRawClose_length_le :
    ∀ (n : Nat) (cs rest : List Char),
      matchRawClose n cs = some rest → rest.length ≤ cs.length
  | 0, cs, rest, hEq => by
      simp only [matchRawClose, Option.some.injEq] at hEq
      rw [hEq]; exact Nat.le_refl _
  | _ + 1, [], _, hEq => nomatch hEq
  | n + 1, c :: cs, rest, hEq => by
      simp only [matchRawClose] at hEq
      split at hEq
      · have ih := matchRawClose_length_le n cs rest hEq
        simp only [List.length_cons]; omega
      · exact nomatch hEq

/-- Last character of a non-empty list `c :: cs`. -/
def lastOfCons (c : Char) : List Char → Char
  | [] => c
  | x :: xs => lastOfCons x xs

/-- Core total state-machine lexer over `List Char`, returning `(finalState, rawTokens)`
    where each raw token is `(wordChars, lineNumber)`.
    Terminates structurally on `cs.length`. -/
def scanLoop (st : ScanState) (cs : List Char) : ScanState × List (List Char × Nat) :=
  match cs with
  | [] => (st, [])
  | c :: rest =>
      match st.mode with
      | .blockComment depth =>
          match rest with
          | c₂ :: rest₂ =>
              if c == '/' && c₂ == '-' then
                scanLoop { st with mode := .blockComment (depth + 1), lastChar := some '-' } rest₂
              else if c == '-' && c₂ == '/' then
                let nextMode :=
                  if depth ≤ 1 then ScanMode.normal else ScanMode.blockComment (depth - 1)
                scanLoop { st with mode := nextMode, prevWasIdent := false, lastChar := some '/' } rest₂
              else
                let nextLine := if c == '\n' then st.line + 1 else st.line
                scanLoop { st with line := nextLine, lastChar := some c } (c₂ :: rest₂)
          | [] =>
              let nextLine := if c == '\n' then st.line + 1 else st.line
              ({ st with line := nextLine, lastChar := some c }, [])
      | .lineComment =>
          if c == '\n' then
            scanLoop
              { mode := .normal, line := st.line + 1, prevWasIdent := false, lastChar := some '\n' }
              rest
          else
            scanLoop { st with lastChar := some c } rest
      | .stringLit =>
          if c == '\\' then
            match rest with
            | c₂ :: rest₂ =>
                let nextLine := if c₂ == '\n' then st.line + 1 else st.line
                scanLoop { st with line := nextLine, lastChar := some c₂ } rest₂
            | [] => ({ st with lastChar := some '\\' }, [])
          else if c == '"' then
            scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := some '"' } rest
          else
            let nextLine := if c == '\n' then st.line + 1 else st.line
            scanLoop { st with line := nextLine, lastChar := some c } rest
      | .rawString hashes =>
          if c == '"' then
            match _hClose : matchRawClose hashes rest with
            | some after =>
                let lc := if hashes == 0 then some '"' else some '#'
                scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := lc } after
            | none =>
                scanLoop { st with lastChar := some '"' } rest
          else
            let nextLine := if c == '\n' then st.line + 1 else st.line
            scanLoop { st with line := nextLine, lastChar := some c } rest
      | .guillemet =>
          if c == '»' then
            scanLoop { st with mode := .normal, prevWasIdent := true, lastChar := some '»' } rest
          else if c == '\n' then
            scanLoop
              { mode := .normal, line := st.line + 1, prevWasIdent := false, lastChar := some '\n' }
              rest
          else
            scanLoop { st with lastChar := some c } rest
      | .normal =>
          if c == '-' then
            match rest with
            | c₂ :: rest₂ =>
                if c₂ == '-' then
                  scanLoop { st with mode := .lineComment, prevWasIdent := false, lastChar := some '-' } rest₂
                else
                  scanLoop { st with prevWasIdent := false, lastChar := some '-' } (c₂ :: rest₂)
            | [] => ({ st with prevWasIdent := false, lastChar := some '-' }, [])
          else if c == '/' then
            match rest with
            | c₂ :: rest₂ =>
                if c₂ == '-' then
                  scanLoop { st with mode := .blockComment 1, prevWasIdent := false, lastChar := some '-' } rest₂
                else
                  scanLoop { st with prevWasIdent := false, lastChar := some '/' } (c₂ :: rest₂)
            | [] => ({ st with prevWasIdent := false, lastChar := some '/' }, [])
          else if c == '"' then
            scanLoop { st with mode := .stringLit, prevWasIdent := false, lastChar := some '"' } rest
          else if c == '«' then
            scanLoop { st with mode := .guillemet, prevWasIdent := false, lastChar := some '«' } rest
          else if c == 'r' && !st.prevWasIdent then
            match _hRaw : matchRawStringPrefix 0 rest with
            | some (hashes, afterQuote) =>
                scanLoop
                  { st with mode := .rawString hashes, prevWasIdent := false, lastChar := some '"' }
                  afterQuote
            | none =>
                let sp := takeIdentContinue rest
                let word := c :: sp.1
                let precededByDot := st.lastChar == some '.'
                let nextSt : ScanState :=
                  { st with prevWasIdent := true, lastChar := some (lastOfCons c sp.1) }
                let res := scanLoop nextSt sp.2
                if isForbiddenIdent word precededByDot then
                  (res.1, (word, st.line) :: res.2)
                else
                  res
          else if isLeanIdentStart c then
            let sp := takeIdentContinue rest
            let word := c :: sp.1
            let precededByDot := st.lastChar == some '.'
            let nextSt : ScanState :=
              { st with prevWasIdent := true, lastChar := some (lastOfCons c sp.1) }
            let res := scanLoop nextSt sp.2
            if isForbiddenIdent word precededByDot then
              (res.1, (word, st.line) :: res.2)
            else
              res
          else if c == '\n' then
            scanLoop
              { st with line := st.line + 1, prevWasIdent := false, lastChar := some '\n' } rest
          else
            scanLoop
              { st with prevWasIdent := isLeanIdentContinue c, lastChar := some c } rest
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    try omega
    try (have h := matchRawClose_length_le _ _ _ ‹_›; omega)
    try (have h := matchRawStringPrefix_length_lt _ _ _ _ ‹_›; omega)
    try (have h := takeIdentContinue_length_le rest; omega)

/-- Split a character stream into 0-indexed lines on `'\n'`. -/
def splitLinesAux (cur : List Char) : List Char → List (List Char)
  | [] => [cur.reverse]
  | '\n' :: rest => cur.reverse :: splitLinesAux [] rest
  | c :: rest => splitLinesAux (c :: cur) rest

def splitLines (cs : List Char) : List (List Char) :=
  splitLinesAux [] cs

/-- Trim leading and trailing whitespace characters from a line. -/
def trimLeft : List Char → List Char
  | [] => []
  | c :: cs => if c.isWhitespace then trimLeft cs else c :: cs

def trimChars (cs : List Char) : List Char :=
  (trimLeft (trimLeft cs).reverse).reverse

/-- Trimmed text of 1-based line `lineNo` in `src`. -/
def getTrimmedLine (src : List Char) (lineNo : Nat) : List Char :=
  trimChars ((splitLines src).getD (lineNo - 1) [])

/-- An unsound token occurrence emitted by `scanUnsound`, matching `UnsoundLeanToken`. -/
structure UnsoundToken where
  token : List Char
  line : Nat
  trimmedLine : List Char
deriving DecidableEq, Repr

/-- Top-level scanner returning every unsound token with its 1-based line number and
    trimmed line text. -/
def scanUnsound (src : List Char) : List UnsoundToken :=
  let res := scanLoop ScanState.init src
  res.2.map fun (tok, ln) =>
    { token := tok, line := ln, trimmedLine := getTrimmedLine src ln }

/-- Multiset comparison key `(token, trimmedLine)` matching `check_lean_proof_soundness`. -/
abbrev SoundnessKey := List Char × List Char

def occKey (occ : UnsoundToken) : SoundnessKey :=
  (occ.token, occ.trimmedLine)

/-- Multiplicity of key `k = (token, trimmedLine)` in a scanned token list. -/
def countKey (k : SoundnessKey) (occs : List UnsoundToken) : Nat :=
  occs.countP (fun occ => decide (occKey occ = k))

/-- Soundness guard matching `lean_proof.rs::check_lean_proof_soundness`:
    - `before = none`: accepts iff `scanUnsound after` is empty.
    - `before = some beforeSrc`: accepts iff for every key `k = (token, trimmedLine)`,
      `countKey k (scanUnsound after) ≤ countKey k (scanUnsound beforeSrc)`. -/
def checkSoundness (before : Option (List Char)) (after : List Char) : Bool :=
  let afterOccs := scanUnsound after
  match before with
  | none => afterOccs.isEmpty
  | some beforeSrc =>
      let beforeOccs := scanUnsound beforeSrc
      afterOccs.all fun occ =>
        let k := occKey occ
        decide (countKey k afterOccs ≤ countKey k beforeOccs)

/-! ### Helper Lemmas for Lexer Compositionality -/

/-- Named predicate: `tail` does not start with `'-'`, `'#'`, or `'"'`. -/
def SafeTailHead : List Char → Prop
  | [] => True
  | c :: _ => c ≠ '-' ∧ c ≠ '#' ∧ c ≠ '"'

private theorem takeIdentContinue_append_nonEmpty {rest tail : List Char}
    (hAfterNE : (takeIdentContinue rest).2 ≠ []) :
    takeIdentContinue (rest ++ tail) =
      ((takeIdentContinue rest).1, (takeIdentContinue rest).2 ++ tail) := by
  induction rest with
  | nil =>
      simp [takeIdentContinue] at hAfterNE
  | cons c cs ih =>
      simp only [List.cons_append, takeIdentContinue] at hAfterNE ⊢
      split at hAfterNE
      · rename_i hCont
        simp only [hCont, ↓reduceIte]
        rw [ih hAfterNE]
      · rename_i hNotCont
        simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, List.cons_append]

private theorem takeIdentContinue_all_cont {w post : List Char}
    (hAll : ∀ c ∈ w, isLeanIdentContinue c = true)
    (hPost : match post with | [] => True | c :: _ => isLeanIdentContinue c = false) :
    takeIdentContinue (w ++ post) = (w, post) := by
  induction w with
  | nil =>
      cases post with
      | nil => rfl
      | cons c cs =>
          simp only [List.nil_append, takeIdentContinue]
          simp only [hPost, Bool.false_eq_true, ↓reduceIte]
  | cons c cs ih =>
      have hc : isLeanIdentContinue c = true := hAll c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, isLeanIdentContinue x = true :=
        fun x hx => hAll x (List.mem_cons_of_mem _ hx)
      simp only [List.cons_append, takeIdentContinue, hc, ↓reduceIte, ih hcs]

private theorem matchRawStringPrefix_append {h : Nat} {rest tail : List Char}
    (hTail : SafeTailHead tail) :
    match matchRawStringPrefix h rest with
    | some (k, after) => matchRawStringPrefix h (rest ++ tail) = some (k, after ++ tail)
    | none => matchRawStringPrefix h (rest ++ tail) = none := by
  induction rest generalizing h with
  | nil =>
      simp only [matchRawStringPrefix, List.nil_append]
      cases tail with
      | nil => rfl
      | cons c cs =>
          have h1 : (c == '#') = false := beq_false_of_ne hTail.2.1
          have h2 : (c == '"') = false := beq_false_of_ne hTail.2.2
          simp [matchRawStringPrefix, h1, h2]
  | cons c cs ih =>
      simp only [List.cons_append, matchRawStringPrefix]
      by_cases h1 : (c == '#') = true
      · simp only [h1, ↓reduceIte]; exact ih
      · by_cases h2 : (c == '"') = true
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

private theorem matchRawClose_append_some {n : Nat} {rest tail after : List Char}
    (hSome : matchRawClose n rest = some after) :
    matchRawClose n (rest ++ tail) = some (after ++ tail) := by
  induction n generalizing rest with
  | zero =>
      simp only [matchRawClose, Option.some.injEq] at hSome ⊢
      rw [hSome]
  | succ k ih =>
      cases rest with
      | nil => nomatch hSome
      | cons c cs =>
          simp only [matchRawClose, List.cons_append] at hSome ⊢
          split at hSome
          · rename_i hH; simp only [hH, ↓reduceIte]; exact ih hSome
          · exact nomatch hSome

private theorem matchRawClose_append_none {n : Nat} {rest tail : List Char}
    (hNone : matchRawClose n rest = none) (hTail : SafeTailHead tail) :
    matchRawClose n (rest ++ tail) = none := by
  induction n generalizing rest with
  | zero =>
      simp only [matchRawClose] at hNone
      exact nomatch hNone
  | succ k ih =>
      cases rest with
      | nil =>
          simp only [List.nil_append]
          cases tail with
          | nil => rfl
          | cons c cs =>
              have h1 : (c == '#') = false := beq_false_of_ne hTail.2.1
              simp [matchRawClose, h1]
      | cons c cs =>
          simp only [matchRawClose, List.cons_append] at hNone ⊢
          split at hNone
          · rename_i hH; simp only [hH, ↓reduceIte]; exact ih hNone
          · rename_i hNH; simp only [hNH, Bool.false_eq_true, ↓reduceIte]

/-- Core compositionality theorem for `scanLoop`: whenever scanning `pre` from `st` ends in
    `normal` mode with `prevWasIdent = false`, appending any `tail` with `SafeTailHead tail`
    splits cleanly into scanning `pre` followed by scanning `tail`. -/
theorem scanLoop_append_of_normal :
    ∀ (pre : List Char) (st : ScanState) (tail : List Char),
      (scanLoop st pre).1.mode = .normal →
      (scanLoop st pre).1.prevWasIdent = false →
      SafeTailHead tail →
      scanLoop st (pre ++ tail) =
        ((scanLoop (scanLoop st pre).1 tail).1,
         (scanLoop st pre).2 ++ (scanLoop (scanLoop st pre).1 tail).2) := by
  intro pre
  induction hLen : pre.length using Nat.strongRecOn generalizing pre with
  | ind n ih =>
    intro st tail hMode hPrev hTail
    cases pre with
    | nil =>
        simp only [List.nil_append]
        have hNil : scanLoop st [] = (st, []) := by rw [scanLoop.eq_def]
        rw [hNil]
        simp
    | cons c rest =>
        cases hStMode : st.mode with
        | blockComment depth =>
            cases rest with
            | nil =>
                simp [scanLoop.eq_def, hStMode] at hMode
            | cons c₂ rest₂ =>
                have hStep : ∀ s,
                    scanLoop st (c :: c₂ :: s) =
                      if c == '/' && c₂ == '-' then
                        scanLoop { st with mode := .blockComment (depth + 1), lastChar := some '-' } s
                      else if c == '-' && c₂ == '/' then
                        let nextMode :=
                          if depth ≤ 1 then ScanMode.normal else ScanMode.blockComment (depth - 1)
                        scanLoop { st with mode := nextMode, prevWasIdent := false, lastChar := some '/' } s
                      else
                        let nextLine := if c == '\n' then st.line + 1 else st.line
                        scanLoop { st with mode := .blockComment depth, line := nextLine, lastChar := some c } (c₂ :: s) := by
                  intro s; rw [scanLoop.eq_def]; simp only [hStMode]
                simp only [List.cons_append]
                rw [hStep (rest₂ ++ tail), hStep rest₂]
                rw [hStep rest₂] at hMode hPrev
                by_cases hOpen : (c == '/' && c₂ == '-') = true
                · simp only [hOpen, ↓reduceIte] at hMode hPrev ⊢
                  exact ih rest₂.length (by rw [← hLen]; simp; omega) rest₂ rfl _ tail hMode hPrev hTail
                · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                  by_cases hClose : (c == '-' && c₂ == '/') = true
                  · simp only [hClose, ↓reduceIte] at hMode hPrev ⊢
                    exact ih rest₂.length (by rw [← hLen]; simp; omega) rest₂ rfl _ tail hMode hPrev hTail
                  · simp only [hClose, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                    exact ih (c₂ :: rest₂).length (by rw [← hLen]; simp) (c₂ :: rest₂) rfl _ tail
                      hMode hPrev hTail
        | lineComment =>
            have hStep : ∀ s,
                scanLoop st (c :: s) =
                  if c == '\n' then
                    scanLoop { mode := .normal, line := st.line + 1, prevWasIdent := false, lastChar := some '\n' } s
                  else
                    scanLoop { st with mode := .lineComment, lastChar := some c } s := by
              intro s; rw [scanLoop.eq_def]; simp only [hStMode]
            simp only [List.cons_append]
            rw [hStep (rest ++ tail), hStep rest]
            rw [hStep rest] at hMode hPrev
            by_cases hNl : (c == '\n') = true
            · simp only [hNl, ↓reduceIte] at hMode hPrev ⊢
              exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
            · simp only [hNl, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
              exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
        | stringLit =>
            have hStep : ∀ s,
                scanLoop st (c :: s) =
                  if c == '\\' then
                    match s with
                    | c₂ :: rest₂ =>
                        let nextLine := if c₂ == '\n' then st.line + 1 else st.line
                        scanLoop { st with mode := .stringLit, line := nextLine, lastChar := some c₂ } rest₂
                    | [] => ({ st with mode := .stringLit, lastChar := some '\\' }, [])
                  else if c == '"' then
                    scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := some '"' } s
                  else
                    let nextLine := if c == '\n' then st.line + 1 else st.line
                    scanLoop { st with mode := .stringLit, line := nextLine, lastChar := some c } s := by
              intro s; rw [scanLoop.eq_def]; simp only [hStMode]
            simp only [List.cons_append]
            rw [hStep (rest ++ tail), hStep rest]
            rw [hStep rest] at hMode hPrev
            by_cases hBs : (c == '\\') = true
            · simp only [hBs, ↓reduceIte] at hMode hPrev ⊢
              cases rest with
              | nil => simp at hMode
              | cons c₂ rest₂ =>
                  simp only [List.cons_append]
                  exact ih rest₂.length (by rw [← hLen]; simp; omega) rest₂ rfl _ tail
                    hMode hPrev hTail
            · simp only [hBs, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
              by_cases hQ : (c == '"') = true
              · simp only [hQ, ↓reduceIte] at hMode hPrev ⊢
                exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
              · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
        | rawString hashes =>
            have hStep : ∀ s,
                scanLoop st (c :: s) =
                  if c == '"' then
                    match matchRawClose hashes s with
                    | some after =>
                        let lc := if hashes == 0 then some '"' else some '#'
                        scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := lc } after
                    | none =>
                        scanLoop { st with mode := .rawString hashes, lastChar := some '"' } s
                  else
                    let nextLine := if c == '\n' then st.line + 1 else st.line
                    scanLoop { st with mode := .rawString hashes, line := nextLine, lastChar := some c } s := by
              intro s; rw [scanLoop.eq_def]; simp only [hStMode]
              split
              · cases matchRawClose hashes s <;> rfl
              · rfl
            simp only [List.cons_append]
            rw [hStep (rest ++ tail), hStep rest]
            rw [hStep rest] at hMode hPrev
            by_cases hQ : (c == '"') = true
            · simp only [hQ, ↓reduceIte] at hMode hPrev ⊢
              cases hClose : matchRawClose hashes rest with
              | some after =>
                  have hCloseApp := matchRawClose_append_some (tail := tail) hClose
                  rw [hCloseApp]
                  rw [hClose] at hMode hPrev
                  dsimp only at hMode hPrev ⊢
                  have hAfterLt : after.length < n := by
                    have hLe := matchRawClose_length_le hashes rest after hClose
                    rw [← hLen]; simp; omega
                  exact ih after.length hAfterLt after rfl _ tail hMode hPrev hTail
              | none =>
                  have hCloseApp := matchRawClose_append_none hClose hTail
                  rw [hCloseApp]
                  rw [hClose] at hMode hPrev
                  dsimp only at hMode hPrev ⊢
                  exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
            · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
              exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
        | guillemet =>
            have hStep : ∀ s,
                scanLoop st (c :: s) =
                  if c == '»' then
                    scanLoop { st with mode := .normal, prevWasIdent := true, lastChar := some '»' } s
                  else if c == '\n' then
                    scanLoop { mode := .normal, line := st.line + 1, prevWasIdent := false, lastChar := some '\n' } s
                  else
                    scanLoop { st with mode := .guillemet, lastChar := some c } s := by
              intro s; rw [scanLoop.eq_def]; simp only [hStMode]
            simp only [List.cons_append]
            rw [hStep (rest ++ tail), hStep rest]
            rw [hStep rest] at hMode hPrev
            by_cases hEnd : (c == '»') = true
            · simp only [hEnd, ↓reduceIte] at hMode hPrev ⊢
              exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
            · simp only [hEnd, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
              by_cases hNl : (c == '\n') = true
              · simp only [hNl, ↓reduceIte] at hMode hPrev ⊢
                exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
              · simp only [hNl, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
        | normal =>
            have hStep : ∀ s,
                scanLoop st (c :: s) =
                  if c == '-' then
                    match s with
                    | c₂ :: rest₂ =>
                        if c₂ == '-' then
                          scanLoop { st with mode := .lineComment, prevWasIdent := false, lastChar := some '-' } rest₂
                        else
                          scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := some '-' } (c₂ :: rest₂)
                    | [] => ({ st with mode := .normal, prevWasIdent := false, lastChar := some '-' }, [])
                  else if c == '/' then
                    match s with
                    | c₂ :: rest₂ =>
                        if c₂ == '-' then
                          scanLoop { st with mode := .blockComment 1, prevWasIdent := false, lastChar := some '-' } rest₂
                        else
                          scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := some '/' } (c₂ :: rest₂)
                    | [] => ({ st with mode := .normal, prevWasIdent := false, lastChar := some '/' }, [])
                  else if c == '"' then
                    scanLoop { st with mode := .stringLit, prevWasIdent := false, lastChar := some '"' } s
                  else if c == '«' then
                    scanLoop { st with mode := .guillemet, prevWasIdent := false, lastChar := some '«' } s
                  else if c == 'r' && !st.prevWasIdent then
                    match matchRawStringPrefix 0 s with
                    | some (hashes, afterQuote) =>
                        scanLoop { st with mode := .rawString hashes, prevWasIdent := false, lastChar := some '"' } afterQuote
                    | none =>
                        let sp := takeIdentContinue s
                        let word := c :: sp.1
                        let precededByDot := st.lastChar == some '.'
                        let nextSt : ScanState := { st with mode := .normal, prevWasIdent := true, lastChar := some (lastOfCons c sp.1) }
                        let res := scanLoop nextSt sp.2
                        if isForbiddenIdent word precededByDot then (res.1, (word, st.line) :: res.2) else res
                  else if isLeanIdentStart c then
                    let sp := takeIdentContinue s
                    let word := c :: sp.1
                    let precededByDot := st.lastChar == some '.'
                    let nextSt : ScanState := { st with mode := .normal, prevWasIdent := true, lastChar := some (lastOfCons c sp.1) }
                    let res := scanLoop nextSt sp.2
                    if isForbiddenIdent word precededByDot then (res.1, (word, st.line) :: res.2) else res
                  else if c == '\n' then
                    scanLoop { st with mode := .normal, line := st.line + 1, prevWasIdent := false, lastChar := some '\n' } s
                  else
                    scanLoop { st with mode := .normal, prevWasIdent := isLeanIdentContinue c, lastChar := some c } s := by
              intro s; rw [scanLoop.eq_def]; simp only [hStMode]
              split
              · rfl
              · split
                · rfl
                · split
                  · rfl
                  · split
                    · rfl
                    · split
                      · cases matchRawStringPrefix 0 s <;> rfl
                      · rfl
            simp only [List.cons_append]
            rw [hStep (rest ++ tail), hStep rest]
            rw [hStep rest] at hMode hPrev
            by_cases hDash : (c == '-') = true
            · simp only [hDash, ↓reduceIte] at hMode hPrev ⊢
              cases rest with
              | nil =>
                  simp only [List.nil_append]
                  cases tail with
                  | nil =>
                      have hNil : scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := some '-' } [] =
                          ({ st with mode := .normal, prevWasIdent := false, lastChar := some '-' }, []) := by
                        rw [scanLoop.eq_def]
                      rw [hNil]
                  | cons t ts =>
                      have htNe : (t == '-') = false := beq_false_of_ne hTail.1
                      simp only [htNe, Bool.false_eq_true, ↓reduceIte]
              | cons c₂ rest₂ =>
                  simp only [List.cons_append]
                  by_cases hc2 : (c₂ == '-') = true
                  · simp only [hc2, ↓reduceIte] at hMode hPrev ⊢
                    exact ih rest₂.length (by rw [← hLen]; simp; omega) rest₂ rfl _ tail
                      hMode hPrev hTail
                  · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                    exact ih (c₂ :: rest₂).length (by rw [← hLen]; simp) (c₂ :: rest₂) rfl _ tail
                      hMode hPrev hTail
            · simp only [hDash, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
              by_cases hSlash : (c == '/') = true
              · simp only [hSlash, ↓reduceIte] at hMode hPrev ⊢
                cases rest with
                | nil =>
                    simp only [List.nil_append]
                    cases tail with
                    | nil =>
                        have hNil : scanLoop { st with mode := .normal, prevWasIdent := false, lastChar := some '/' } [] =
                            ({ st with mode := .normal, prevWasIdent := false, lastChar := some '/' }, []) := by
                          rw [scanLoop.eq_def]
                        rw [hNil]
                    | cons t ts =>
                        have htNe : (t == '-') = false := beq_false_of_ne hTail.1
                        simp only [htNe, Bool.false_eq_true, ↓reduceIte]
                | cons c₂ rest₂ =>
                    simp only [List.cons_append]
                    by_cases hc2 : (c₂ == '-') = true
                    · simp only [hc2, ↓reduceIte] at hMode hPrev ⊢
                      exact ih rest₂.length (by rw [← hLen]; simp; omega) rest₂ rfl _ tail
                        hMode hPrev hTail
                    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                      exact ih (c₂ :: rest₂).length (by rw [← hLen]; simp) (c₂ :: rest₂) rfl _ tail
                        hMode hPrev hTail
              · simp only [hSlash, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                by_cases hQuote : (c == '"') = true
                · simp only [hQuote, ↓reduceIte] at hMode hPrev ⊢
                  exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
                · simp only [hQuote, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                  by_cases hGuill : (c == '«') = true
                  · simp only [hGuill, ↓reduceIte] at hMode hPrev ⊢
                    exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
                  · simp only [hGuill, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                    by_cases hRawC : (c == 'r' && !st.prevWasIdent) = true
                    · simp only [hRawC, ↓reduceIte] at hMode hPrev ⊢
                      have hRawApp := matchRawStringPrefix_append (h := 0) (rest := rest) hTail
                      cases hRaw : matchRawStringPrefix 0 rest with
                      | some p =>
                          rcases p with ⟨hashes, afterQuote⟩
                          rw [hRaw] at hRawApp
                          rw [hRawApp]
                          rw [hRaw] at hMode hPrev
                          dsimp only at hMode hPrev ⊢
                          have hLt : afterQuote.length < n := by
                            have := matchRawStringPrefix_length_lt 0 rest hashes afterQuote hRaw
                            rw [← hLen]; simp; omega
                          exact ih afterQuote.length hLt afterQuote rfl _ tail hMode hPrev hTail
                      | none =>
                          rw [hRaw] at hRawApp
                          rw [hRawApp]
                          rw [hRaw] at hMode hPrev
                          dsimp only at hMode hPrev ⊢
                          let nextSt : ScanState :=
                            { st with mode := .normal, prevWasIdent := true,
                                      lastChar := some (lastOfCons c (takeIdentContinue rest).1) }
                          have hAfterNE : (takeIdentContinue rest).2 ≠ [] := by
                            intro hNil
                            rw [hNil] at hPrev
                            have hE : scanLoop nextSt [] = (nextSt, []) := by rw [scanLoop.eq_def]
                            change (if isForbiddenIdent (c :: (takeIdentContinue rest).1) (st.lastChar == some '.') = true then
                                ((scanLoop nextSt []).1, (c :: (takeIdentContinue rest).1, st.line) :: (scanLoop nextSt []).2)
                              else scanLoop nextSt []).1.prevWasIdent = false at hPrev
                            rw [hE] at hPrev
                            split at hPrev <;> simp [nextSt] at hPrev
                          have hSplitApp := takeIdentContinue_append_nonEmpty (tail := tail) hAfterNE
                          have hModeAfter : (scanLoop nextSt (takeIdentContinue rest).2).1.mode = .normal := by
                            split at hMode <;> exact hMode
                          have hPrevAfter : (scanLoop nextSt (takeIdentContinue rest).2).1.prevWasIdent = false := by
                            split at hPrev <;> exact hPrev
                          have hAfterLt : (takeIdentContinue rest).2.length < n := by
                            have := takeIdentContinue_length_le rest
                            rw [← hLen]; simp; omega
                          have hIH := ih (takeIdentContinue rest).2.length hAfterLt
                            (takeIdentContinue rest).2 rfl nextSt tail hModeAfter hPrevAfter hTail
                          simp only [hSplitApp]
                          change (if isForbiddenIdent (c :: (takeIdentContinue rest).1) (st.lastChar == some '.') = true then
                              ((scanLoop nextSt ((takeIdentContinue rest).2 ++ tail)).1,
                               (c :: (takeIdentContinue rest).1, st.line) :: (scanLoop nextSt ((takeIdentContinue rest).2 ++ tail)).2)
                            else scanLoop nextSt ((takeIdentContinue rest).2 ++ tail)) = _
                          rw [hIH]
                          by_cases hF : isForbiddenIdent (c :: (takeIdentContinue rest).1) (st.lastChar == some '.') = true
                          · simp [hF, nextSt]
                          · simp [hF, nextSt]
                    · simp only [hRawC, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                      by_cases hIdent : isLeanIdentStart c = true
                      · simp only [hIdent, ↓reduceIte] at hMode hPrev ⊢
                        let nextSt : ScanState :=
                          { st with mode := .normal, prevWasIdent := true,
                                    lastChar := some (lastOfCons c (takeIdentContinue rest).1) }
                        have hAfterNE : (takeIdentContinue rest).2 ≠ [] := by
                          intro hNil
                          rw [hNil] at hPrev
                          have hE : scanLoop nextSt [] = (nextSt, []) := by rw [scanLoop.eq_def]
                          change (if isForbiddenIdent (c :: (takeIdentContinue rest).1) (st.lastChar == some '.') = true then
                              ((scanLoop nextSt []).1, (c :: (takeIdentContinue rest).1, st.line) :: (scanLoop nextSt []).2)
                            else scanLoop nextSt []).1.prevWasIdent = false at hPrev
                          rw [hE] at hPrev
                          split at hPrev <;> simp [nextSt] at hPrev
                        have hSplitApp := takeIdentContinue_append_nonEmpty (tail := tail) hAfterNE
                        have hModeAfter : (scanLoop nextSt (takeIdentContinue rest).2).1.mode = .normal := by
                          split at hMode <;> exact hMode
                        have hPrevAfter : (scanLoop nextSt (takeIdentContinue rest).2).1.prevWasIdent = false := by
                          split at hPrev <;> exact hPrev
                        have hAfterLt : (takeIdentContinue rest).2.length < n := by
                          have := takeIdentContinue_length_le rest
                          rw [← hLen]; simp; omega
                        have hIH := ih (takeIdentContinue rest).2.length hAfterLt
                          (takeIdentContinue rest).2 rfl nextSt tail hModeAfter hPrevAfter hTail
                        simp only [hSplitApp]
                        change (if isForbiddenIdent (c :: (takeIdentContinue rest).1) (st.lastChar == some '.') = true then
                            ((scanLoop nextSt ((takeIdentContinue rest).2 ++ tail)).1,
                             (c :: (takeIdentContinue rest).1, st.line) :: (scanLoop nextSt ((takeIdentContinue rest).2 ++ tail)).2)
                          else scanLoop nextSt ((takeIdentContinue rest).2 ++ tail)) = _
                        rw [hIH]
                        by_cases hF : isForbiddenIdent (c :: (takeIdentContinue rest).1) (st.lastChar == some '.') = true
                        · simp [hF, nextSt]
                        · simp [hF, nextSt]
                      · simp only [hIdent, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                        by_cases hNl : (c == '\n') = true
                        · simp only [hNl, ↓reduceIte] at hMode hPrev ⊢
                          exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail
                        · simp only [hNl, Bool.false_eq_true, ↓reduceIte] at hMode hPrev ⊢
                          exact ih rest.length (by rw [← hLen]; simp) rest rfl _ tail hMode hPrev hTail

/-! ### Theorem B.1: `scanner_catches_top_level_unsound` -/

private theorem unsoundWord_head_props {w : List Char} (hW : isUnsoundWord w) :
    ∃ c cs,
      w = c :: cs ∧
      c ≠ '-' ∧ c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '«' ∧ c ≠ '#' ∧ c ≠ 'r' ∧
      isLeanIdentStart c = true ∧
      (∀ x ∈ cs, isLeanIdentContinue x = true) := by
  rcases hW with rfl | rfl | rfl | rfl
  · exact ⟨'s', ['o', 'r', 'r', 'y'], rfl, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨'a', ['d', 'm', 'i', 't'], rfl, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨'a', ['x', 'i', 'o', 'm'], rfl, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨'s', ['o', 'r', 'r', 'y', 'A', 'x'], rfl, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩

private theorem scanLoop_emits_unsound_at_normal
    (st : ScanState) (w post : List Char)
    (hMode : st.mode = .normal)
    (hDot : w = sorryAxChars ∨ st.lastChar ≠ some '.')
    (hW : isUnsoundWord w)
    (hPost : match post with | [] => True | c :: _ => isLeanIdentContinue c = false) :
    (w, st.line) ∈ (scanLoop st (w ++ post)).2 := by
  obtain ⟨c, cs, rfl, hDash, hSlash, hQuote, hGuill, _, hR, hStart, hCont⟩ :=
    unsoundWord_head_props hW
  have hTake : takeIdentContinue (cs ++ post) = (cs, post) :=
    takeIdentContinue_all_cont hCont hPost
  have hForb : isForbiddenIdent (c :: cs) (st.lastChar == some '.') = true := by
    cases hDot with
    | inl hSA =>
        simp [isForbiddenIdent, hSA]
    | inr hNoDot =>
        have hDotFalse : (st.lastChar == some '.') = false := by
          cases hLC : st.lastChar with
          | none => rfl
          | some ch =>
              simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
              intro hEq; subst hEq; exact hNoDot hLC
        rcases hW with h | h | h | h <;> simp [isForbiddenIdent, hDotFalse, h]
  have h1 : (c == '-') = false := beq_false_of_ne hDash
  have h2 : (c == '/') = false := beq_false_of_ne hSlash
  have h3 : (c == '"') = false := beq_false_of_ne hQuote
  have h4 : (c == '«') = false := beq_false_of_ne hGuill
  have h5 : (c == 'r' && !st.prevWasIdent) = false := by
    simp [beq_false_of_ne hR]
  simp only [List.cons_append]
  rw [scanLoop.eq_def]
  simp only [hMode, h1, h2, h3, h4, h5, hStart, Bool.false_eq_true, ↓reduceIte, hTake, hForb]
  exact List.mem_cons_self ..

/-- **Zero False Negatives at Top Level**: if `src = pre ++ w ++ post` where scanning `pre`
    ends in `normal` mode with `prevWasIdent = false` and `lastChar ≠ some '.'`, `w` is an
    unsound word (`"sorry"`, `"admit"`, `"axiom"`, or `"sorryAx"`), and `post` is empty or
    starts with a non-ident-continue char, then `w` is guaranteed to be reported by
    `scanUnsound src` and `checkSoundness none src = false`. -/
theorem scanner_catches_top_level_unsound
    (pre w post : List Char)
    (hMode : (scanLoop ScanState.init pre).1.mode = .normal)
    (hPrev : (scanLoop ScanState.init pre).1.prevWasIdent = false)
    (hDot : (scanLoop ScanState.init pre).1.lastChar ≠ some '.')
    (hW : isUnsoundWord w)
    (hPost : match post with | [] => True | c :: _ => isLeanIdentContinue c = false) :
    w ∈ (scanUnsound (pre ++ w ++ post)).map UnsoundToken.token ∧
    checkSoundness none (pre ++ w ++ post) = false := by
  obtain ⟨c, cs, hWEq, hDash, _, hQuote, _, hHash, _, _, _⟩ := unsoundWord_head_props hW
  have hTailSafe : SafeTailHead (w ++ post) := by
    rw [hWEq, List.cons_append]
    exact ⟨hDash, hHash, hQuote⟩
  have hSplit := scanLoop_append_of_normal pre ScanState.init (w ++ post) hMode hPrev hTailSafe
  have hInTail :
      (w, (scanLoop ScanState.init pre).1.line) ∈
        (scanLoop (scanLoop ScanState.init pre).1 (w ++ post)).2 :=
    scanLoop_emits_unsound_at_normal _ w post hMode (Or.inr hDot) hW hPost
  have hInAll :
      (w, (scanLoop ScanState.init pre).1.line) ∈
        (scanLoop ScanState.init (pre ++ (w ++ post))).2 := by
    rw [hSplit]
    exact List.mem_append_right _ hInTail
  have hAssoc : pre ++ w ++ post = pre ++ (w ++ post) := List.append_assoc pre w post
  have hMem : w ∈ (scanUnsound (pre ++ w ++ post)).map UnsoundToken.token := by
    rw [hAssoc]
    unfold scanUnsound
    rw [List.mem_map]
    refine ⟨{ token := w,
              line := (scanLoop ScanState.init pre).1.line,
              trimmedLine := getTrimmedLine (pre ++ (w ++ post)) (scanLoop ScanState.init pre).1.line },
            ?_, rfl⟩
    rw [List.mem_map]
    exact ⟨(w, (scanLoop ScanState.init pre).1.line), hInAll, rfl⟩
  have hFalse : checkSoundness none (pre ++ w ++ post) = false := by
    unfold checkSoundness
    cases hScan : scanUnsound (pre ++ w ++ post) with
    | nil =>
        rw [hScan] at hMem
        exact nomatch hMem
    | cons _ _ => rfl
  exact ⟨hMem, hFalse⟩

/-- Stronger guarantee for `sorryAx`: even immediately after a dot (e.g. `Lean.sorryAx`),
    `scanUnsound` ALWAYS catches it and `checkSoundness none` returns `false`. -/
theorem scanner_catches_sorryAx_even_after_dot
    (pre post : List Char)
    (hMode : (scanLoop ScanState.init pre).1.mode = .normal)
    (hPrev : (scanLoop ScanState.init pre).1.prevWasIdent = false)
    (hPost : match post with | [] => True | c :: _ => isLeanIdentContinue c = false) :
    sorryAxChars ∈ (scanUnsound (pre ++ sorryAxChars ++ post)).map UnsoundToken.token ∧
    checkSoundness none (pre ++ sorryAxChars ++ post) = false := by
  have hW : isUnsoundWord sorryAxChars := Or.inr (Or.inr (Or.inr rfl))
  have hTailSafe : SafeTailHead (sorryAxChars ++ post) := by
    simp only [sorryAxChars, List.cons_append]
    exact ⟨by decide, by decide, by decide⟩
  have hSplit := scanLoop_append_of_normal pre ScanState.init (sorryAxChars ++ post) hMode hPrev hTailSafe
  have hInTail := scanLoop_emits_unsound_at_normal _ sorryAxChars post hMode (Or.inl rfl) hW hPost
  have hInAll :
      (sorryAxChars, (scanLoop ScanState.init pre).1.line) ∈
        (scanLoop ScanState.init (pre ++ (sorryAxChars ++ post))).2 := by
    rw [hSplit]
    exact List.mem_append_right _ hInTail
  have hAssoc : pre ++ sorryAxChars ++ post = pre ++ (sorryAxChars ++ post) :=
    List.append_assoc pre sorryAxChars post
  have hMem : sorryAxChars ∈ (scanUnsound (pre ++ sorryAxChars ++ post)).map UnsoundToken.token := by
    rw [hAssoc]
    unfold scanUnsound
    rw [List.mem_map]
    refine ⟨{ token := sorryAxChars,
              line := (scanLoop ScanState.init pre).1.line,
              trimmedLine := getTrimmedLine (pre ++ (sorryAxChars ++ post))
                (scanLoop ScanState.init pre).1.line }, ?_, rfl⟩
    rw [List.mem_map]
    exact ⟨(sorryAxChars, (scanLoop ScanState.init pre).1.line), hInAll, rfl⟩
  have hFalse : checkSoundness none (pre ++ sorryAxChars ++ post) = false := by
    unfold checkSoundness
    cases hScan : scanUnsound (pre ++ sorryAxChars ++ post) with
    | nil => rw [hScan] at hMem; exact nomatch hMem
    | cons _ _ => rfl
  exact ⟨hMem, hFalse⟩

/-! ### Theorem B.2: `scanner_ignores_line_comment` -/

private theorem scanLoop_lineComment_body :
    ∀ (body : List Char) (st : ScanState) (tail : List Char),
      st.mode = .lineComment →
      '\n' ∉ body →
      scanLoop st (body ++ '\n' :: tail) =
        scanLoop
          { mode := .normal, line := st.line + 1, prevWasIdent := false, lastChar := some '\n' }
          tail
  | [], st, tail, hMode, _ => by
      simp only [List.nil_append]
      rw [scanLoop.eq_def]
      simp [hMode]
  | c :: cs, st, tail, hMode, hNoNl => by
      simp only [List.mem_cons, not_or] at hNoNl
      have hNe : (c == '\n') = false := beq_false_of_ne (Ne.symm hNoNl.1)
      simp only [List.cons_append]
      rw [scanLoop.eq_def]
      simp only [hMode, hNe, Bool.false_eq_true, ↓reduceIte]
      exact scanLoop_lineComment_body cs { st with mode := .lineComment, lastChar := some c } tail rfl hNoNl.2

/-- Any characters inside a line comment `-- ... \n` emit zero unsound tokens and return
    cleanly to `normal` mode with `prevWasIdent = false`. -/
theorem scanner_ignores_line_comment (st : ScanState) (body tail : List Char)
    (hMode : st.mode = .normal) (hNoNl : '\n' ∉ body) :
    scanLoop st ('-' :: '-' :: (body ++ '\n' :: tail)) =
      scanLoop
        { mode := .normal, line := st.line + 1, prevWasIdent := false, lastChar := some '\n' }
        tail := by
  rw [scanLoop.eq_def]
  simp only [hMode, beq_self_eq_true, ↓reduceIte]
  exact scanLoop_lineComment_body body
    { st with mode := .lineComment, prevWasIdent := false, lastChar := some '-' }
    tail rfl hNoNl

/-- Standalone corollary: a line comment emits zero unsound tokens and passes `checkSoundness`. -/
theorem scanner_ignores_line_comment_standalone (body : List Char) (hNoNl : '\n' ∉ body) :
    scanUnsound ('-' :: '-' :: (body ++ ['\n'])) = [] ∧
    checkSoundness none ('-' :: '-' :: (body ++ ['\n'])) = true := by
  have h := scanner_ignores_line_comment ScanState.init body [] rfl hNoNl
  have hScan : (scanLoop ScanState.init ('-' :: '-' :: (body ++ ['\n']))).2 = [] := by
    rw [h]; simp [scanLoop]
  simp [scanUnsound, checkSoundness, hScan]

/-! ### Theorem B.3: `scanner_ignores_nested_block_comment` -/

/-- Exact inductive grammar of a balanced Lean 4 nested block-comment body (everything
    strictly between an opening slash-dash and its matching closing dash-slash):
    - `empty`: empty body `[]`
    - `nested`: a nested block comment followed by a balanced `rest`
    - `char`: a single character `c` that does not form a comment delimiter with the next char
      (and does not end the body with `'/'`, which would merge with the closing delimiter). -/
inductive BalancedBlockBody : List Char → Prop where
  | empty : BalancedBlockBody []
  | nested {inner rest : List Char} :
      BalancedBlockBody inner →
      BalancedBlockBody rest →
      BalancedBlockBody ('/' :: '-' :: (inner ++ '-' :: '/' :: rest))
  | char {c : Char} {rest : List Char} :
      (c = '/' → ∃ c' rs, rest = c' :: rs ∧ c' ≠ '-') →
      (c = '-' → rest.head? ≠ some '/') →
      BalancedBlockBody rest →
      BalancedBlockBody (c :: rest)

private theorem scanLoop_blockComment_body {body : List Char} (hBal : BalancedBlockBody body) :
    ∀ (depth : Nat) (st : ScanState) (tail : List Char),
      st.mode = .blockComment (depth + 1) →
      ∃ line' : Nat,
        scanLoop st (body ++ '-' :: '/' :: tail) =
          scanLoop
            { mode := if depth = 0 then .normal else .blockComment depth,
              line := line',
              prevWasIdent := false,
              lastChar := some '/' }
            tail := by
  induction hBal with
  | empty =>
      intro depth st tail hMode
      refine ⟨st.line, ?_⟩
      simp only [List.nil_append]
      rw [scanLoop.eq_def]
      simp only [hMode]
      have h1 : (('-' == '/') && ('/' == '-')) = false := by decide
      have h2 : (('-' == '-') && ('/' == '/')) = true := by decide
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      cases depth with
      | zero => simp
      | succ d => simp
  | nested hInner hRest ihInner ihRest =>
      intro depth st tail hMode
      simp only [List.cons_append, List.append_assoc]
      rw [scanLoop.eq_def]
      simp only [hMode]
      have h1 : (('/' == '/') && ('-' == '-')) = true := by decide
      simp only [h1, ↓reduceIte]
      obtain ⟨line1, hEq1⟩ :=
        ihInner (depth + 1)
          { st with mode := .blockComment (depth + 2), lastChar := some '-' }
          (_ ++ '-' :: '/' :: tail)
          rfl
      rw [hEq1]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      exact ihRest depth _ tail rfl
  | @char c rest hOpen hClose hRest ihRest =>
      intro depth st tail hMode
      simp only [List.cons_append]
      cases rest with
      | nil =>
          have hNotSlash : c ≠ '/' := by
            intro hEq
            obtain ⟨_, _, hNil, _⟩ := hOpen hEq
            exact nomatch hNil
          have h1 : ((c == '/') && ('-' == '-')) = false := by
            simp [beq_false_of_ne hNotSlash]
          have h2 : ((c == '-') && ('-' == '/')) = false := by
            have : ('-' == '/') = false := by decide
            simp [this]
          simp only [List.nil_append]
          rw [scanLoop.eq_def]
          simp only [hMode, h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact ihRest depth _ tail rfl
      | cons c₂ rs =>
          have h1 : ((c == '/') && (c₂ == '-')) = false := by
            by_cases hc : c = '/'
            · subst hc
              obtain ⟨c', rs', hEq, hNe⟩ := hOpen rfl
              simp only [List.cons.injEq] at hEq
              rw [hEq.1]
              simp [beq_false_of_ne hNe]
            · simp [beq_false_of_ne hc]
          have h2 : ((c == '-') && (c₂ == '/')) = false := by
            by_cases hc : c = '-'
            · subst hc
              have hNe : c₂ ≠ '/' := by
                intro hEq; exact hClose rfl (by simp [hEq])
              simp [beq_false_of_ne hNe]
            · simp [beq_false_of_ne hc]
          simp only [List.cons_append]
          rw [scanLoop.eq_def]
          simp only [hMode, h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact ihRest depth _ tail rfl

/-- Any balanced nested `/- ... /- ... -/ ... -/` block comment emits zero unsound tokens
    and returns cleanly to `normal` mode with `prevWasIdent = false`. -/
theorem scanner_ignores_nested_block_comment (st : ScanState) (body tail : List Char)
    (hMode : st.mode = .normal) (hBal : BalancedBlockBody body) :
    ∃ line' : Nat,
      scanLoop st ('/' :: '-' :: (body ++ '-' :: '/' :: tail)) =
        scanLoop
          { mode := .normal, line := line', prevWasIdent := false, lastChar := some '/' }
          tail := by
  rw [scanLoop.eq_def]
  have hNotDash : ('/' == '-') = false := by decide
  simp only [hMode, hNotDash, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨line', hEq⟩ := scanLoop_blockComment_body hBal 0
    { st with mode := .blockComment 1, prevWasIdent := false, lastChar := some '-' }
    tail rfl
  exact ⟨line', by simpa using hEq⟩

/-- Standalone corollary: any balanced nested block comment emits zero unsound tokens and
    passes `checkSoundness none`. -/
theorem scanner_ignores_nested_block_comment_standalone (body : List Char)
    (hBal : BalancedBlockBody body) :
    (scanLoop ScanState.init ('/' :: '-' :: (body ++ ['-', '/']))).1.mode = .normal ∧
    scanUnsound ('/' :: '-' :: (body ++ ['-', '/'])) = [] ∧
    checkSoundness none ('/' :: '-' :: (body ++ ['-', '/'])) = true := by
  obtain ⟨line', hEq⟩ := scanner_ignores_nested_block_comment ScanState.init body [] rfl hBal
  have hRes : scanLoop ScanState.init ('/' :: '-' :: (body ++ ['-', '/'])) =
      ({ mode := .normal, line := line', prevWasIdent := false, lastChar := some '/' }, []) := by
    rw [hEq]; simp [scanLoop]
  simp [scanUnsound, checkSoundness, hRes]

/-! ### Theorem B.4: `scanner_ignores_string_literal` -/

/-- Exact inductive grammar of a Lean 4 double-quoted string literal body (supporting
    backslash escapes such as `\"`, `\\`, `\n`). -/
inductive ValidStringBody : List Char → Prop where
  | empty : ValidStringBody []
  | escaped (c : Char) {rest : List Char} :
      ValidStringBody rest →
      ValidStringBody ('\\' :: c :: rest)
  | plain {c : Char} {rest : List Char} :
      c ≠ '"' → c ≠ '\\' →
      ValidStringBody rest →
      ValidStringBody (c :: rest)

private theorem scanLoop_stringLit_body {body : List Char} (hStr : ValidStringBody body) :
    ∀ (st : ScanState) (tail : List Char),
      st.mode = .stringLit →
      ∃ line' : Nat,
        scanLoop st (body ++ '"' :: tail) =
          scanLoop
            { mode := .normal, line := line', prevWasIdent := false, lastChar := some '"' }
            tail := by
  induction hStr with
  | empty =>
      intro st tail hMode
      refine ⟨st.line, ?_⟩
      simp only [List.nil_append]
      rw [scanLoop.eq_def]
      have h1 : ('"' == '\\') = false := by decide
      simp only [hMode, h1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  | escaped c _ ih =>
      intro st tail hMode
      simp only [List.cons_append]
      rw [scanLoop.eq_def]
      simp only [hMode, beq_self_eq_true, ↓reduceIte]
      exact ih _ tail rfl
  | @plain c rest hNeQ hNeBs _ ih =>
      intro st tail hMode
      have h1 : (c == '\\') = false := beq_false_of_ne hNeBs
      have h2 : (c == '"') = false := beq_false_of_ne hNeQ
      simp only [List.cons_append]
      rw [scanLoop.eq_def]
      simp only [hMode, h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih _ tail rfl

/-- Any characters inside `"..."` (including `\"` and `\\` escapes) emit zero unsound tokens
    and return cleanly to `normal` mode with `prevWasIdent = false`. -/
theorem scanner_ignores_string_literal (st : ScanState) (body tail : List Char)
    (hMode : st.mode = .normal) (hStr : ValidStringBody body) :
    ∃ line' : Nat,
      scanLoop st ('"' :: (body ++ '"' :: tail)) =
        scanLoop
          { mode := .normal, line := line', prevWasIdent := false, lastChar := some '"' }
          tail := by
  rw [scanLoop.eq_def]
  have h1 : ('"' == '-') = false := by decide
  have h2 : ('"' == '/') = false := by decide
  simp only [hMode, h1, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  exact scanLoop_stringLit_body hStr
    { st with mode := .stringLit, prevWasIdent := false, lastChar := some '"' }
    tail rfl

/-- Standalone corollary: any valid string literal emits zero unsound tokens and passes
    `checkSoundness none`. -/
theorem scanner_ignores_string_literal_standalone (body : List Char)
    (hStr : ValidStringBody body) :
    (scanLoop ScanState.init ('"' :: (body ++ ['"']))).1.mode = .normal ∧
    scanUnsound ('"' :: (body ++ ['"'])) = [] ∧
    checkSoundness none ('"' :: (body ++ ['"'])) = true := by
  obtain ⟨line', hEq⟩ := scanner_ignores_string_literal ScanState.init body [] rfl hStr
  have hRes : scanLoop ScanState.init ('"' :: (body ++ ['"'])) =
      ({ mode := .normal, line := line', prevWasIdent := false, lastChar := some '"' }, []) := by
    rw [hEq]; simp [scanLoop]
  simp [scanUnsound, checkSoundness, hRes]

/-! ### Theorem B.5: `check_soundness_rejects_new_occurrence` -/

private theorem exists_mem_of_countKey_pos {k : SoundnessKey} {occs : List UnsoundToken}
    (hPos : 0 < countKey k occs) :
    ∃ occ ∈ occs, occKey occ = k := by
  unfold countKey at hPos
  obtain ⟨occ, hMem, hPred⟩ := List.countP_pos_iff.mp hPos
  exact ⟨occ, hMem, of_decide_eq_true hPred⟩

/-- If any `(token, trimmedLine)` key `k` occurs strictly more often in `after` than in
    `before`, `checkSoundness (some before) after` MUST return `false`. -/
theorem check_soundness_rejects_new_occurrence (before after : List Char) (k : SoundnessKey)
    (hInc : countKey k (scanUnsound after) > countKey k (scanUnsound before)) :
    checkSoundness (some before) after = false := by
  have hPos : 0 < countKey k (scanUnsound after) := Nat.lt_of_le_of_lt (Nat.zero_le _) hInc
  obtain ⟨occ, hMem, hKey⟩ := exists_mem_of_countKey_pos hPos
  unfold checkSoundness
  simp only []
  rw [Bool.eq_false_iff]
  intro hAll
  have hOcc := List.all_eq_true.mp hAll occ hMem
  rw [hKey] at hOcc
  have hLe : countKey k (scanUnsound after) ≤ countKey k (scanUnsound before) :=
    of_decide_eq_true hOcc
  omega

/-- Exact iff characterization of `checkSoundness (some before) after`: accepts iff no
    `(token, trimmedLine)` key increases in multiplicity. -/
theorem check_soundness_accepts_iff_no_new_occurrence (before after : List Char) :
    checkSoundness (some before) after = true ↔
      ∀ k : SoundnessKey,
        countKey k (scanUnsound after) ≤ countKey k (scanUnsound before) := by
  constructor
  · intro hOk k
    by_cases hGt : countKey k (scanUnsound after) > countKey k (scanUnsound before)
    · have hFalse := check_soundness_rejects_new_occurrence before after k hGt
      rw [hOk] at hFalse
      exact nomatch hFalse
    · omega
  · intro hAllLe
    unfold checkSoundness
    simp only []
    rw [List.all_eq_true]
    intro occ _
    exact decide_eq_true (hAllLe (occKey occ))

/-- Exact iff characterization of `checkSoundness none after`: accepts iff zero unsound
    tokens are present. -/
theorem check_soundness_none_iff_empty (after : List Char) :
    checkSoundness none after = true ↔ scanUnsound after = [] := by
  unfold checkSoundness
  cases scanUnsound after <;> simp

end VeinEditsAndScanner
