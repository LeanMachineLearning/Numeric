/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation
public import Numeric.NDArray.Affine

/-!
# Basic indexing

The array API's basic indexing: a list of integers, slices `start:stop:step`, at most one ellipsis
`...`, and `newaxis`. `NDArray.index? a items` resolves the index expression against the shape of `a`
(`resolveIndex`) and returns the selected entries.

* An integer selects one position along its axis and removes the axis. Negative integers count from
  the end. Out-of-range integers are errors.
* A slice selects positions `start, start + step, …` along its axis, with Python's rules for
  defaults, negative values and clamping (`Slice.normalize`).
* `...` stands for as many full slices as needed, and missing trailing items are full slices.
* `newaxis` inserts an axis of length `1`.

`resolveIndex_valid` proves that a resolved index only selects positions inside the array, and
`getElem_index` gives the entries of the result.
-/

@[expose] public section

universe u

namespace Numeric

/-- A slice `start:stop:step`, as in Python. A missing component takes its default value. -/
structure Slice where
  start : Option Int := none
  stop : Option Int := none
  step : Option Int := none
deriving Repr, DecidableEq, Inhabited

/-- An entry of a basic index: an integer, a slice, an ellipsis `...` or `newaxis`. -/
inductive IndexItem where
  | int (i : Int)
  | slice (s : Slice)
  | ellipsis
  | newaxis
deriving Repr, DecidableEq, Inhabited

/-- Python's clamping of a slice bound to `[lower, upper]`, after adding `n` to negative values. -/
def Slice.clampBound (n : Nat) (lower upper : Int) (b : Int) : Int :=
  max lower (min upper (if b < 0 then b + n else b))

/-- The first selected position, the step and the number of selected positions of the slice `sl`
along an axis of length `n`, following Python's `slice.indices`. Returns `none` for a zero step. -/
def Slice.normalize (sl : Slice) (n : Nat) : Option (Int × Int × Nat) :=
  let step := sl.step.getD 1
  if step = 0 then none
  else if step < 0 then
    let start := match sl.start with
      | none => (n : Int) - 1
      | some b => clampBound n (-1) (n - 1) b
    let stop := match sl.stop with
      | none => -1
      | some b => clampBound n (-1) (n - 1) b
    some (start, step, (if stop < start then (start - stop - 1) / (-step) + 1 else 0).toNat)
  else
    let start := match sl.start with
      | none => 0
      | some b => clampBound n 0 n b
    let stop := match sl.stop with
      | none => (n : Int)
      | some b => clampBound n 0 n b
    some (start, step, (if start < stop then (stop - start - 1) / step + 1 else 0).toNat)

theorem Slice.clampBound_mem {n : Nat} {lower upper b : Int} (h : lower ≤ upper) :
    lower ≤ clampBound n lower upper b ∧ clampBound n lower upper b ≤ upper := by
  unfold clampBound
  lia

theorem Slice.bound_mem {n : Nat} {lower upper d : Int} (h : lower ≤ upper) (hd : lower ≤ d ∧ d ≤ upper)
    (b : Option Int) :
    lower ≤ (match b with | none => d | some b => clampBound n lower upper b) ∧
      (match b with | none => d | some b => clampBound n lower upper b) ≤ upper := by
  cases b with
  | none => exact hd
  | some b => exact clampBound_mem h

/-- Every position selected by a normalized slice lies inside the axis. -/
theorem Slice.normalize_mem {sl : Slice} {n : Nat} {start step : Int} {len : Nat}
    (h : sl.normalize n = some (start, step, len)) {k : Nat} (hk : k < len) :
    0 ≤ start + k * step ∧ start + k * step < n := by
  unfold normalize at h
  generalize hst : sl.step.getD 1 = st at h
  by_cases h0 : st = 0
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hneg : st < 0
    · simp only [hneg, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      have hs := Slice.bound_mem (n := n) (lower := -1) (upper := n - 1) (d := n - 1) (by lia)
        (by lia) sl.start
      have ht := Slice.bound_mem (n := n) (lower := -1) (upper := n - 1) (d := -1) (by lia)
        (by lia) sl.stop
      rw [h1] at hs
      rw [h1] at h3
      generalize (match sl.stop with
        | none => -1
        | some b => clampBound n (-1) (n - 1) b) = stop at ht h3
      subst h3
      rw [Int.lt_toNat] at hk
      split at hk
      · have hd : 0 < -st := by lia
        have hq : (k : Int) ≤ (start - stop - 1) / (-st) := by
          generalize (start - stop - 1) / (-st) = q at hk ⊢
          lia
        have hkd : (k : Int) * (-st) ≤ start - stop - 1 := (Int.le_ediv_iff_mul_le hd).1 hq
        have e : (k : Int) * st = -((k : Int) * (-st)) := by rw [Int.mul_neg, Int.neg_neg]
        rw [e]
        have : 0 ≤ (k : Int) * (-st) := Int.mul_nonneg (by lia) (by lia)
        generalize (k : Int) * (-st) = m at *
        lia
      · lia
    · simp only [hneg, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      have hs := Slice.bound_mem (n := n) (lower := 0) (upper := n) (d := 0) (by lia)
        (by lia) sl.start
      have ht := Slice.bound_mem (n := n) (lower := 0) (upper := n) (d := n) (by lia)
        (by lia) sl.stop
      rw [h1] at hs
      rw [h1] at h3
      generalize (match sl.stop with
        | none => (n : Int)
        | some b => clampBound n 0 n b) = stop at ht h3
      subst h3
      rw [Int.lt_toNat] at hk
      split at hk
      · have hd : 0 < st := by lia
        have hq : (k : Int) ≤ (stop - start - 1) / st := by
          generalize (stop - start - 1) / st = q at hk ⊢
          lia
        have hkd : (k : Int) * st ≤ stop - start - 1 := (Int.le_ediv_iff_mul_le hd).1 hq
        have : 0 ≤ (k : Int) * st := Int.mul_nonneg (by lia) (by lia)
        generalize (k : Int) * st = m at *
        lia
      · lia

/-! ### Resolved indices -/

/-- One step of a resolved basic index. -/
inductive AxisSel where
  /-- Select position `i` of the next input axis, which does not appear in the output. -/
  | index (i : Nat)
  /-- Select positions `start + k * step`, for `k < len`, of the next input axis. -/
  | range (start step : Int) (len : Nat)
  /-- Insert an output axis of length `1`. -/
  | newaxis
deriving Repr, Inhabited

/-- A resolved index selects positions inside the shape `s`. -/
def AxisSel.Valid : List AxisSel → Shape → Prop
  | [], [] => True
  | .index i :: ops, n :: s => i < n ∧ Valid ops s
  | .range start step len :: ops, n :: s =>
    (∀ k < len, 0 ≤ start + k * step ∧ start + k * step < n) ∧ Valid ops s
  | .newaxis :: ops, s => Valid ops s
  | _, _ => False

/-- The shape selected by a resolved index. -/
def AxisSel.outShape : List AxisSel → Shape
  | [] => []
  | .index _ :: ops => outShape ops
  | .range _ _ len :: ops => len :: outShape ops
  | .newaxis :: ops => 1 :: outShape ops

/-- The multi-index of the input at the multi-index `j` of the output. -/
def AxisSel.source : List AxisSel → List Nat → List Nat
  | [], _ => []
  | .index i :: ops, j => i :: source ops j
  | .range start step _ :: ops, j :: js => (start + j * step).toNat :: source ops js
  | .newaxis :: ops, _ :: js => source ops js
  | _, _ => []

theorem AxisSel.inBounds_source : {ops : List AxisSel} → {s : Shape} → {j : List Nat} →
    Valid ops s → InBounds j (outShape ops) → InBounds (source ops j) s
  | [], [], [], _, _ => trivial
  | .index i :: ops, n :: s, j, hv, hj => ⟨hv.1, inBounds_source (ops := ops) (s := s) (j := j) hv.2 hj⟩
  | .range start step len :: ops, n :: s, j :: js, hv, hj => by
    refine ⟨?_, inBounds_source (ops := ops) (s := s) (j := js) hv.2 hj.2⟩
    have := hv.1 j hj.1
    show (start + (j : Int) * step).toNat < n
    lia
  | .newaxis :: ops, s, _ :: js, hv, hj => inBounds_source (ops := ops) (s := s) (j := js) hv hj.2
  | [], [], _ :: _, _, hj => by simp [outShape] at hj
  | [], _ :: _, _, hv, _ => by simp [Valid] at hv
  | .index _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, _ :: _, [], _, hj => by simp [outShape] at hj
  | .newaxis :: _, _, [], _, hj => by simp [outShape] at hj

/-- The offset and the strides of the affine index map of a resolved index, for the row-major
strides `cs` of the input. -/
def AxisSel.affine : List AxisSel → List Int → Int × List Int
  | [], _ => (0, [])
  | .index i :: ops, c :: cs => ((i : Int) * c + (affine ops cs).1, (affine ops cs).2)
  | .range start step _ :: ops, c :: cs =>
    (start * c + (affine ops cs).1, step * c :: (affine ops cs).2)
  | .newaxis :: ops, cs => ((affine ops cs).1, 0 :: (affine ops cs).2)
  | _, _ => (0, [])

theorem AxisSel.length_affine : {ops : List AxisSel} → {s : Shape} → {cs : List Int} →
    Valid ops s → cs.length = s.length → (affine ops cs).2.length = (outShape ops).length
  | [], [], [], _, _ => rfl
  | .index _ :: ops, _ :: s, _ :: cs, hv, hl =>
    length_affine (ops := ops) (s := s) (cs := cs) hv.2 (by simpa using hl)
  | .range _ _ _ :: ops, _ :: s, _ :: cs, hv, hl => by
    simp only [affine, outShape, List.length_cons]
    rw [length_affine (ops := ops) (s := s) (cs := cs) hv.2 (by simpa using hl)]
  | .newaxis :: ops, s, cs, hv, hl => by
    simp only [affine, outShape, List.length_cons]
    rw [length_affine (ops := ops) (s := s) (cs := cs) hv hl]
  | [], [], _ :: _, _, hl => by simp at hl
  | [], _ :: _, _, hv, _ => by simp [Valid] at hv
  | .index _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .index _ :: _, _ :: _, [], _, hl => by simp at hl
  | .range _ _ _ :: _, _ :: _, [], _, hl => by simp at hl

/-- The affine certificate of a resolved index. -/
theorem AxisSel.dot_source : {ops : List AxisSel} → {s : Shape} → {j : List Nat} → {cs : List Int} →
    Valid ops s → InBounds j (outShape ops) → cs.length = s.length →
    dot (source ops j) cs = (affine ops cs).1 + dot j (affine ops cs).2
  | [], [], [], [], _, _, _ => by simp [source, affine]
  | .index i :: ops, _ :: s, j, c :: cs, hv, hj, hl => by
    simp only [source, affine, dot_cons_cons]
    rw [dot_source (ops := ops) (s := s) (j := j) (cs := cs) hv.2 hj (by simpa using hl)]
    lia
  | .range start step len :: ops, _ :: s, x :: js, c :: cs, hv, hj, hl => by
    simp only [source, affine, dot_cons_cons]
    rw [dot_source (ops := ops) (s := s) (j := js) (cs := cs) hv.2 hj.2 (by simpa using hl)]
    have hpos := (hv.1 x hj.1).1
    rw [Int.toNat_of_nonneg hpos, Int.add_mul, Int.mul_assoc]
    lia
  | .newaxis :: ops, s, x :: js, cs, hv, hj, hl => by
    simp only [source, affine, dot_cons_cons, Int.mul_zero, Int.zero_add]
    exact dot_source (ops := ops) (s := s) (j := js) (cs := cs) hv hj.2 hl
  | [], [], _ :: _, _, _, hj, _ => by simp [outShape] at hj
  | [], [], [], _ :: _, _, _, hl => by simp at hl
  | [], _ :: _, _, _, hv, _, _ => by simp [Valid] at hv
  | .index _ :: _, [], _, _, hv, _, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, [], _, _, hv, _, _ => by simp [Valid] at hv
  | .index _ :: _, _ :: _, _, [], _, _, hl => by simp at hl
  | .range _ _ _ :: _, _ :: _, _, [], _, _, hl => by simp at hl
  | .range _ _ _ :: _, _ :: _, [], _ :: _, _, hj, _ => by simp [outShape] at hj
  | .newaxis :: _, _, [], _, _, hj, _ => by simp [outShape] at hj

/-- The number of input axes that a resolved index consumes. -/
def AxisSel.consumed : AxisSel → Nat
  | .index _ => 1
  | .range _ _ _ => 1
  | .newaxis => 0

/-- An integer index along an axis of length `n`, possibly negative and then counted from the end,
as a position in `0, …, n - 1`. -/
def normalizeIndex (n : Nat) (i : Int) : Option Nat :=
  if 0 ≤ i ∧ i < n then some i.toNat
  else if i < 0 ∧ 0 ≤ i + n then some (i + n).toNat
  else none

theorem normalizeIndex_lt {n : Nat} {i : Int} {k : Nat} (h : normalizeIndex n i = some k) : k < n := by
  unfold normalizeIndex at h
  split at h
  · cases h; lia
  · split at h
    · cases h; lia
    · cases h

/-- Resolves the items of a basic index, without ellipsis, against the input axes `s`. -/
def resolveItems : List IndexItem → Shape → Except String (List AxisSel)
  | [], [] => .ok []
  -- Missing trailing items are full slices.
  | [], n :: s => (resolveItems [] s).map (.range 0 1 n :: ·)
  | .int i :: items, n :: s =>
    match normalizeIndex n i with
    | some k => (resolveItems items s).map (.index k :: ·)
    | none => .error s!"index {i} is out of bounds for an axis of length {n}"
  | .slice sl :: items, n :: s =>
    match sl.normalize n with
    | none => .error "slice step cannot be zero"
    | some (start, step, len) => (resolveItems items s).map (.range start step len :: ·)
  | .newaxis :: items, s => (resolveItems items s).map (.newaxis :: ·)
  | .ellipsis :: _, _ => .error "an ellipsis must be expanded before resolution"
  | _ :: _, [] => .error "too many indices for the array"

/-- Replaces the ellipsis, if any, by as many full slices as needed for `ndim` axes. -/
def expandEllipsis (items : List IndexItem) (ndim : Nat) : Except String (List IndexItem) :=
  let consumed := items.countP fun | .int _ | .slice _ => true | _ => false
  match items.count .ellipsis with
  | 0 => .ok items
  | 1 =>
    if consumed ≤ ndim then
      .ok (items.flatMap fun
        | .ellipsis => List.replicate (ndim - consumed) (.slice {})
        | it => [it])
    else .error "too many indices for the array"
  | _ => .error "an index can only have a single ellipsis"

/-- Resolves a basic index against the shape `s`. -/
def resolveIndex (items : List IndexItem) (s : Shape) : Except String (List AxisSel) := do
  let items ← expandEllipsis items s.length
  resolveItems items s

theorem resolveItems_valid {items : List IndexItem} {s : Shape} {ops : List AxisSel}
    (h : resolveItems items s = .ok ops) : AxisSel.Valid ops s := by
  induction items generalizing s ops with
  | nil =>
    induction s generalizing ops with
    | nil => simp [resolveItems] at h; cases h; trivial
    | cons n s ih =>
      simp only [resolveItems] at h
      cases hr : resolveItems [] s with
      | error e => simp [hr, Except.map] at h
      | ok rest =>
        simp only [hr, Except.map, Except.ok.injEq] at h
        subst h
        refine ⟨fun k hk => ?_, ih hr⟩
        simp; lia
  | cons it items ih =>
    cases it with
    | newaxis =>
      simp only [resolveItems] at h
      cases hr : resolveItems items s with
      | error e => simp [hr, Except.map] at h
      | ok rest =>
        simp only [hr, Except.map, Except.ok.injEq] at h
        subst h
        have := ih hr
        cases s <;> exact this
    | ellipsis => cases s <;> simp [resolveItems] at h
    | int i =>
      cases s with
      | nil => simp [resolveItems] at h
      | cons n s =>
        simp only [resolveItems] at h
        split at h
        · rename_i k hk
          cases hr : resolveItems items s with
          | error e => simp [hr, Except.map] at h
          | ok rest =>
            simp only [hr, Except.map, Except.ok.injEq] at h
            subst h
            exact ⟨normalizeIndex_lt hk, ih hr⟩
        · cases h
    | slice sl =>
      cases s with
      | nil => simp [resolveItems] at h
      | cons n s =>
        simp only [resolveItems] at h
        split at h
        · cases h
        · rename_i start step len hsl
          cases hr : resolveItems items s with
          | error e => simp [hr, Except.map] at h
          | ok rest =>
            simp only [hr, Except.map, Except.ok.injEq] at h
            subst h
            exact ⟨fun k hk => Slice.normalize_mem hsl hk, ih hr⟩

/-- A resolved index selects positions inside the array. -/
theorem resolveIndex_valid {items : List IndexItem} {s : Shape} {ops : List AxisSel}
    (h : resolveIndex items s = .ok ops) : AxisSel.Valid ops s := by
  simp only [resolveIndex, bind, Except.bind] at h
  split at h
  · cases h
  · exact resolveItems_valid h

namespace NDArray

variable {α : Type u} [Storage α]

/-- The entries of `a` selected by the resolved index `ops`. This is an affine gather (a strided
view, in NumPy's terms), computed row by row. -/
@[specialize] def index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) : NDArray α :=
  a.gatherCert (AxisSel.outShape ops) (AxisSel.source ops) (fun _ hj => AxisSel.inBounds_source h hj)
    (AxisSel.affine ops (cstrides a.shape)).1 (AxisSel.affine ops (cstrides a.shape)).2
    (AxisSel.length_affine h (length_cstrides _)) fun _ hj => by
      rw [flatIndex_eq_dot]
      exact AxisSel.dot_source h hj (length_cstrides _)

@[simp] theorem shape_index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    (a.index ops h).shape = AxisSel.outShape ops := by
  simp [index]

@[simp] theorem getElem_index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (j : List Nat) (hj : InBounds j (a.index ops h).shape) :
    (a.index ops h)[j] = a[AxisSel.source ops j]'(AxisSel.inBounds_source h (by simpa using hj)) :=
  getElem_gatherCert ..

/-- Basic indexing, as in the array API: the entries of `a` selected by `items`, or an error
message. -/
def index? (a : NDArray α) (items : List IndexItem) : Except String (NDArray α) :=
  match h : resolveIndex items a.shape with
  | .ok ops => .ok (a.index ops (resolveIndex_valid h))
  | .error e => .error e

/-- Basic indexing, as in the array API. Panics on an invalid index. -/
def index! (a : NDArray α) (items : List IndexItem) : NDArray α :=
  match a.index? items with
  | .ok b => b
  | .error e => panic! e

end NDArray

end Numeric
