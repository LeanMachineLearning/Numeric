/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation
public import Numeric.Properties.NDArray.Manipulation
public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation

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
`getElem_index` gives the entries of the result. On a resolved index, `index` is a specification, the
gather along `AxisSel.source`; its code is `indexImpl`, an affine gather (`index_eq_indexImpl`).

## Assignment

NumPy's `a[idx] = v` changes `a` in place. Numeric arrays are values: `NDArray.setIndex? a items v`
returns the array `a` with the entries selected by `items` replaced by those of `v`, broadcast to the
shape of the selection, and `NDArray.fillIndex? a items x` replaces them by `x`. On a resolved index,
`setIndex` and `fillIndex` are specifications, scatters (`NDArray.scatter`); their code,
`setIndexImpl` and `fillIndexImpl`, writes the entries in place when the buffer of `a` is not shared
(`Storage.scatterRows`), so that a sequence of assignments to an array that is not used elsewhere
copies nothing. As in NumPy:

* `v` may have more axes than the selection, if the extra leading axes have length `1`
  (`stripOnes`);
* an index made of one integer per axis selects a single entry, and `v` must then be
  0-dimensional (NumPy refuses a one-entry array of higher dimension there).
-/

public section

universe u v

namespace Numeric

/-- A slice `start:stop:step`, as in Python. A missing component takes its default value. -/
structure Slice where
  start : Option Int := none
  stop : Option Int := none
  step : Option Int := none
deriving Repr, @[expose] DecidableEq, Inhabited

/-- An entry of a basic index: an integer, a slice, an ellipsis `...` or `newaxis`. -/
inductive IndexItem where
  | int (i : Int)
  | slice (s : Slice)
  | ellipsis
  | newaxis
deriving Repr, @[expose] DecidableEq, Inhabited

/-- Python's clamping of a slice bound to `[lower, upper]`, after adding `n` to negative values. -/
@[expose] def Slice.clampBound (n : Nat) (lower upper : Int) (b : Int) : Int :=
  max lower (min upper (if b < 0 then b + n else b))

/-- The first selected position, the step and the number of selected positions of the slice `sl`
along an axis of length `n`, following Python's `slice.indices`. Returns `none` for a zero step. -/
@[expose] def Slice.normalize (sl : Slice) (n : Nat) : Option (Int × Int × Nat) :=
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
@[expose] def AxisSel.Valid : List AxisSel → Shape → Prop
  | [], [] => True
  | .index i :: ops, n :: s => i < n ∧ Valid ops s
  | .range start step len :: ops, n :: s =>
    (∀ k < len, 0 ≤ start + k * step ∧ start + k * step < n) ∧ Valid ops s
  | .newaxis :: ops, s => Valid ops s
  | _, _ => False

/-- The shape selected by a resolved index. -/
@[expose] def AxisSel.outShape : List AxisSel → Shape
  | [] => []
  | .index _ :: ops => outShape ops
  | .range _ _ len :: ops => len :: outShape ops
  | .newaxis :: ops => 1 :: outShape ops

/-- The multi-index of the input at the multi-index `j` of the output. -/
@[expose] def AxisSel.source : List AxisSel → List Nat → List Nat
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
@[expose] def AxisSel.affine : List AxisSel → List Int → Int × List Int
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

/-- Whether a resolved index selects every entry in place: full slices only. -/
@[expose] def AxisSel.isIdentity : List AxisSel → Shape → Bool
  | [], [] => true
  | .range start step len :: ops, n :: s =>
    start == 0 && step == 1 && len == n && AxisSel.isIdentity ops s
  | _, _ => false

theorem AxisSel.outShape_of_isIdentity : {ops : List AxisSel} → {s : Shape} → isIdentity ops s = true →
    outShape ops = s
  | [], [], _ => rfl
  | .range start step len :: ops, n :: s, h => by
    simp only [isIdentity, Bool.and_eq_true, beq_iff_eq] at h
    rw [outShape, h.1.2, outShape_of_isIdentity h.2]
  | [], _ :: _, h | .index _ :: _, _, h | .newaxis :: _, _, h | .range _ _ _ :: _, [], h => by
    simp [isIdentity] at h

theorem AxisSel.source_of_isIdentity : {ops : List AxisSel} → {s : Shape} → isIdentity ops s = true →
    {j : List Nat} → j.length = s.length → source ops j = j
  | [], [], _, [], _ => rfl
  | .range start step len :: ops, n :: s, h, x :: js, hj => by
    simp only [isIdentity, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hj
    rw [source, h.1.1.1, h.1.1.2, source_of_isIdentity h.2 hj]
    simp
  | [], _ :: _, h, _, _ | .index _ :: _, _, h, _, _ | .newaxis :: _, _, h, _, _
  | .range _ _ _ :: _, [], h, _, _ => by simp [isIdentity] at h
  | [], [], _, _ :: _, hj | .range _ _ _ :: _, _ :: _, _, [], hj => by simp at hj

/-- The number of input axes that a resolved index consumes. -/
@[expose] def AxisSel.consumed : AxisSel → Nat
  | .index _ => 1
  | .range _ _ _ => 1
  | .newaxis => 0

/-- An integer index along an axis of length `n`, possibly negative and then counted from the end,
as a position in `0, …, n - 1`. -/
@[expose] def normalizeIndex (n : Nat) (i : Int) : Option Nat :=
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

/-- The full slices of the axes `s`: the resolution of the items missing at the end of an index. -/
@[expose] def AxisSel.fullSlices : Shape → List AxisSel
  | [] => []
  | n :: s => .range 0 1 n :: fullSlices s

theorem AxisSel.valid_fullSlices : (s : Shape) → Valid (fullSlices s) s
  | [] => trivial
  | n :: s => ⟨fun k hk => by simp; lia, valid_fullSlices s⟩

/-- Resolves the items of a basic index, without ellipsis, against the input axes `s`. It recurses on
the items only (missing trailing items are `AxisSel.fullSlices`), so that the kernel evaluates it. -/
@[expose] def resolveItems : List IndexItem → Shape → Except String (List AxisSel)
  | [], [] => .ok []
  -- Missing trailing items are full slices.
  | [], n :: s => .ok (.range 0 1 n :: AxisSel.fullSlices s)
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
@[expose] def expandEllipsis (items : List IndexItem) (ndim : Nat) : Except String (List IndexItem) :=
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
@[expose] def resolveIndex (items : List IndexItem) (s : Shape) : Except String (List AxisSel) := do
  let items ← expandEllipsis items s.length
  resolveItems items s

theorem resolveItems_valid {items : List IndexItem} {s : Shape} {ops : List AxisSel}
    (h : resolveItems items s = .ok ops) : AxisSel.Valid ops s := by
  induction items generalizing s ops with
  | nil =>
    cases s with
    | nil => simp [resolveItems] at h; cases h; trivial
    | cons n s =>
      simp only [resolveItems, Except.ok.injEq] at h
      subst h
      exact AxisSel.valid_fullSlices (n :: s)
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

/-- Whether `items` is NumPy's full integer index of an array with `ndim` axes: one integer per axis,
and nothing else. NumPy then assigns a single entry, from a 0-dimensional value only. -/
@[expose] def isFullIntIndex (items : List IndexItem) (ndim : Nat) : Bool :=
  items.length == ndim && items.all fun | .int _ => true | _ => false

/-- The shape `s` of a value assigned to a selection with `n` axes, without its extra leading axes of
length `1`: NumPy strips them before broadcasting. -/
@[expose] def stripOnes : Shape → Nat → Shape
  | [], _ => []
  | d :: s, n => if d = 1 ∧ n < s.length + 1 then stripOnes s n else d :: s

theorem size_stripOnes : (s : Shape) → (n : Nat) → Shape.size (stripOnes s n) = Shape.size s
  | [], _ => rfl
  | d :: s, n => by
    unfold stripOnes
    split
    · rename_i hd
      rw [size_stripOnes s n, Shape.size_cons, hd.1, Nat.one_mul]
    · rfl

/-! ### Writing into a selection -/

namespace Storage

variable {α : Type u} [Storage α]

/-- `scatterRows`, with the size of the buffer. -/
@[inline] def scatterRowsAux {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) : {c : Buf α // size c = size b} :=
  ufold Q (fun q hq (c : {c : Buf α // size c = size b}) =>
    let r := row q hq
    ufold L (fun l hl (c : {c : Buf α // size c = size b}) =>
      ⟨set c.1 (pos r l hl) (val r l hl) (by rw [c.2]; exact hpos q hq l hl),
        by rw [size_set, c.2]⟩) c)
    ⟨b, rfl⟩

/-- Writes, for each row `q < Q` and then each `l < L`, the entry `val r l` at the position
`pos r l` of `b`, where `r := row q` is computed once per row. The buffer is changed in place when it
is not shared. When two writes go to the same position, the last one stays. -/
@[inline] def scatterRows {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) : Buf α :=
  (scatterRowsAux Q L row pos val b hpos).1

theorem size_scatterRows {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) :
    size (scatterRows Q L row pos val b hpos) = size b :=
  (scatterRowsAux Q L row pos val b hpos).2

/-- `scatterRows` writes `val` at the positions `pos` in the order of the rows, then of the entries
of each row. -/
theorem toArray_scatterRows {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) :
    toArray (scatterRows Q L row pos val b hpos) =
      Nat.fold (Q * L) (fun k hk acc =>
        acc.setIfInBounds (pos (row (k / L) (Nat.div_lt_of_lt_mul' hk)) (k % L) (Nat.mod_lt_of_lt_mul hk))
          (val (row (k / L) (Nat.div_lt_of_lt_mul' hk)) (k % L) (Nat.mod_lt_of_lt_mul hk))) (toArray b) := by
  unfold scatterRows scatterRowsAux
  simp only [ufold_eq_fold]
  rw [Nat.fold_fold_eq_fold_mul Q L (fun q hq l hl (c : {c : Buf α // size c = size b}) =>
    ⟨set c.1 (pos (row q hq) l hl) (val (row q hq) l hl) (by rw [c.2]; exact hpos q hq l hl),
      by rw [size_set, c.2]⟩)]
  refine Nat.apply_fold_eq_fold (fun c : {c : Buf α // size c = size b} => toArray c.1) _ _ _ ?_ _
  intro k hk c
  simp only [toArray_set, Array.setIfInBounds_def]
  split
  · rfl
  · rename_i hn
    exact absurd (by rw [← size_eq, c.2]; exact hpos _ _ _ _) hn

end Storage

open Shape in
/-- The multi-index of `t ≠ []` at the row-major position `k` splits into the multi-index of its row
in `t.dropLast` and its position along the last axis. -/
theorem unflattenIndex_eq_dropLast_append {t : Shape} (ht : t ≠ []) {k : Nat} (hk : k < Shape.size t) :
    unflattenIndex t k = unflattenIndex t.dropLast (k / t.getLast ht) ++ [k % t.getLast ht] := by
  have hj := inBounds_unflattenIndex hk
  obtain ⟨hq, hl⟩ := NDArray.flatIndex_div_mod_getLast ht hj
  obtain ⟨hj1, -, hj3⟩ := inBounds_dropLast_append ht hj
  rw [flatIndex_unflattenIndex hk] at hq hl
  rw [hq, hl, unflattenIndex_flatIndex hj1]
  exact hj3

namespace NDArray

variable {α : Type u} [Storage α]

/-- The entries of `a` selected by the resolved index `ops`: the entry at `j` is the entry of `a` at
`AxisSel.source ops j`. This is the specification; the code is `indexImpl` (`index_eq_indexImpl`). -/
@[expose] noncomputable def index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    NDArray α :=
  a.gather (AxisSel.outShape ops) (AxisSel.source ops) fun _ hj => AxisSel.inBounds_source h hj

/-- `index` as an affine gather (a strided view, in NumPy's terms), computed row by row, or `a`
itself, without a copy, when `ops` selects every entry in place. -/
@[specialize] def indexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    NDArray α :=
  if AxisSel.isIdentity ops a.shape then a
  else
    a.gatherCert (AxisSel.outShape ops) (AxisSel.source ops) (fun _ hj => AxisSel.inBounds_source h hj)
      (AxisSel.affine ops (cstrides a.shape)).1 (AxisSel.affine ops (cstrides a.shape)).2
      (AxisSel.length_affine h (length_cstrides _)) fun _ hj => by
        rw [flatIndex_eq_dot]
        exact AxisSel.dot_source h hj (length_cstrides _)

/-- A resolved index that selects every entry in place selects `a`. -/
theorem index_of_isIdentity (a : NDArray α) {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (hi : AxisSel.isIdentity ops a.shape = true) : a.index ops h = a := by
  apply NDArray.ext (by simp only [index, gather, shape_ofFn]; exact AxisSel.outShape_of_isIdentity hi)
  intro j hj _
  simp only [index, gather, getElem_ofFn]
  refine getElem_congr (AxisSel.source_of_isIdentity hi ?_) _
  rw [hj.length_eq]
  simp only [index, gather, shape_ofFn, AxisSel.outShape_of_isIdentity hi]

/-- The code of `index` computes `index`. -/
@[csimp] theorem index_eq_indexImpl : @index = @indexImpl := by
  funext α _ a ops h
  unfold indexImpl
  split
  · rename_i hi
    exact index_of_isIdentity a h hi
  apply NDArray.ext (by simp only [index, gather, shape_ofFn]; exact (shape_gatherCert ..).symm)
  intro j _ _
  simp only [index, gather, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

/-- Basic indexing, as in the array API: the entries of `a` selected by `items`, or an error
message. -/
@[expose] def index? (a : NDArray α) (items : List IndexItem) : Except String (NDArray α) :=
  match h : resolveIndex items a.shape with
  | .ok ops => .ok (a.index ops (resolveIndex_valid h))
  | .error e => .error e

/-- Basic indexing, as in the array API. Panics on an invalid index. -/
def index! (a : NDArray α) (items : List IndexItem) : NDArray α :=
  match a.index? items with
  | .ok b => b
  | .error e => panic! e

/-! ### Assignment -/

theorem index_cert {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape) :
    ∀ j, InBounds j (AxisSel.outShape ops) →
      (Shape.flatIndex a.shape (AxisSel.source ops j) : Int) =
        (AxisSel.affine ops (cstrides a.shape)).1 + dot j (AxisSel.affine ops (cstrides a.shape)).2 :=
  fun _ hj => by
    rw [flatIndex_eq_dot]
    exact AxisSel.dot_source h hj (length_cstrides _)

/-- The affine index map of the selection of a resolved index is valid. -/
theorem index_affineValid {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape) :
    AffineValid a (AxisSel.outShape ops) (AxisSel.affine ops (cstrides a.shape)).1
      (AxisSel.affine ops (cstrides a.shape)).2 :=
  affineValid_of_cert a (fun _ hj => AxisSel.inBounds_source h hj) (index_cert h)

/-- Replaces the entry at the row-major position `k`, in place when the buffer is not shared. -/
@[inline] def setFlat (a : NDArray α) (k : Nat) (x : α) (hk : k < a.shape.size) : NDArray α where
  shape := a.shape
  buf := Storage.set a.buf k x (by rw [a.size_buf]; exact hk)
  size_buf := by rw [Storage.size_set, a.size_buf]

/-- Writes into the entries of `a` selected by the resolved index `ops`, whose selection has the shape
`t ≠ []`, row by row along the last axis of `t`: entry `l` of row `q` gets `val (vrow q) l`, where
`vrow q` is computed once per row. In place when the buffer of `a` is not shared. -/
@[inline] def scatterIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops ≠ []) {γ : Type v}
    (vrow : (q : Nat) → q < Shape.size (AxisSel.outShape ops).dropLast → γ)
    (val : γ → (l : Nat) → l < (AxisSel.outShape ops).getLast ht → α) : NDArray α :=
  let aff := AxisSel.affine ops (cstrides a.shape)
  let st' := aff.2.dropLast
  let sL := aff.2.getLast?.getD 0
  let L := (AxisSel.outShape ops).getLast ht
  { shape := a.shape
    buf := Storage.scatterRows (Shape.size (AxisSel.outShape ops).dropLast) L
      (fun q hq => (affineRowOf a (AxisSel.outShape ops) aff.1 aff.2 (index_affineValid h)
        (AxisSel.outShape ops).dropLast L st' sL (eq_dropLast_append_getLast ht)
        (st_split (AxisSel.length_affine h (length_cstrides _)) ht)
        (by simp [st', aff, AxisSel.length_affine h (length_cstrides _)]) q hq, vrow q hq))
      (fun r l _ => r.1.1.at l) (fun r l hl => val r.2 l hl) a.buf
      (fun q hq l hl => (affineRowOf a (AxisSel.outShape ops) aff.1 aff.2 (index_affineValid h)
        (AxisSel.outShape ops).dropLast L st' sL (eq_dropLast_append_getLast ht)
        (st_split (AxisSel.length_affine h (length_cstrides _)) ht)
        (by simp [st', aff, AxisSel.length_affine h (length_cstrides _)]) q hq).2 l hl)
    size_buf := by rw [Storage.size_scatterRows, a.size_buf] }

/-- The row-major position, in `a`, of the only entry selected by a resolved index whose selection is
0-dimensional. -/
theorem index_pos_lt {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops = []) :
    (AxisSel.affine ops (cstrides a.shape)).1.toNat < a.shape.size := by
  have := index_affineValid h [] (by rw [ht]; trivial)
  simp only [dot_nil_left, Int.add_zero] at this
  lia

section Scatter

open Shape

/-- The array `a` with the entry `f j` written at the multi-index `g j`, for the multi-indices `j` of
`t` in row-major order: where several `j` have the same `g j`, the last write stays. This is the
counterpart of `gather` for writes, which the specifications of assignments use. -/
@[expose] noncomputable def scatter (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α) :
    NDArray α :=
  let xs : Vector α a.shape.size := Fin.foldl t.size (fun xs k =>
    xs.set (flatIndex a.shape (g (unflattenIndex t k))) (f _ (inBounds_unflattenIndex k.2))
      (flatIndex_lt (hg _ (inBounds_unflattenIndex k.2)))) ⟨a.toArray, a.size_toArray⟩
  ofArray a.shape xs.toArray xs.size_toArray

@[simp] theorem shape_scatter (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α) :
    (a.scatter t g hg f).shape = a.shape := by
  rfl

/-- `scatter` writes the entries `f j` at the positions of the `g j` in the entries of `a`, in the
row-major order of `t`. -/
theorem toArray_scatter (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α) :
    (a.scatter t g hg f).toArray =
      Nat.fold t.size (fun k hk acc => acc.setIfInBounds (flatIndex a.shape (g (unflattenIndex t k)))
        (f _ (inBounds_unflattenIndex hk))) a.toArray := by
  simp only [scatter, toArray_ofArray, Fin.foldl_eq_finRange_foldl, Nat.fold_eq_finRange_foldl]
  exact Vector.toArray_foldl_set (fun k : Fin t.size => flatIndex a.shape (g (unflattenIndex t k)))
    (fun k => flatIndex_lt (hg _ (inBounds_unflattenIndex k.2)))
    (fun k => f _ (inBounds_unflattenIndex k.2)) _ _

/-- NumPy's `a[idx] = v` for the resolved basic index `ops`: the entries of `a` selected by `ops` are
replaced by the entries of `v` broadcast to the shape of the selection, in the row-major order of
the selection. This is the specification; the code is `setIndexImpl` (`setIndex_eq_setIndexImpl`). -/
@[expose] noncomputable def setIndex (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    NDArray α :=
  a.scatter (AxisSel.outShape ops) (AxisSel.source ops) (fun _ hj => AxisSel.inBounds_source h hj)
    fun j hj => v[broadcastIndex v.shape j]'(inBounds_broadcastIndex hv hj)

/-- `setIndex`, written in place, row by row, when the buffer of `a` is not shared. -/
@[specialize] def setIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) : NDArray α :=
  if ht : AxisSel.outShape ops = [] then
    a.setFlat (AxisSel.affine ops (cstrides a.shape)).1.toNat
      (Storage.get v.buf 0 (by
        rw [v.size_buf]
        have := hv.1
        rw [ht, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
        rw [this]; exact Nat.one_pos))
      (index_pos_lt h ht)
  else
    let sv := bcastStep v.shape (AxisSel.outShape ops)
    a.scatterIndex ops h ht
      (fun q hq => (⟨bcastRowBase v.shape (AxisSel.outShape ops) q, fun _ hl =>
        v.size_buf ▸ bcastPos_lt hv ht hq hl⟩ : RowBase v ((AxisSel.outShape ops).getLast ht) sv))
      (fun r l hl => Storage.get v.buf (bcastPos r.1 sv l) (r.2 l hl))

@[simp] theorem shape_setIndexImpl (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndexImpl ops h v hv).shape = a.shape := by
  unfold setIndexImpl
  split <;> rfl

/-- The position, in `a`, of entry `l` of row `q` of the selection of a resolved index. -/
theorem affineRowOf_at_index {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops ≠ []) {k : Nat} (hk : k < Shape.size (AxisSel.outShape ops)) (ht' hst hlen hq) :
    (affineRowOf a (AxisSel.outShape ops) (AxisSel.affine ops (cstrides a.shape)).1
      (AxisSel.affine ops (cstrides a.shape)).2 (index_affineValid h) (AxisSel.outShape ops).dropLast
      ((AxisSel.outShape ops).getLast ht) (AxisSel.affine ops (cstrides a.shape)).2.dropLast
      ((AxisSel.affine ops (cstrides a.shape)).2.getLast?.getD 0) ht' hst hlen
      (k / (AxisSel.outShape ops).getLast ht) hq).1.at (k % (AxisSel.outShape ops).getLast ht) =
      flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)) := by
  have hL : 0 < (AxisSel.outShape ops).getLast ht := by
    rw [size_eq_size_dropLast_mul ht] at hk
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk)
  have hl := Nat.mod_lt k hL
  have hb := (index_affineValid h).row ht' hst hlen hq hl
  have h0 := (index_affineValid h).row ht' hst hlen hq hL
  simp only [affineRowOf]
  rw [RowPos.at_ofInt, rowPosNat_eq (by simp at h0; lia) hb.1]
  have e := affineRowPos_eq (t' := (AxisSel.outShape ops).dropLast)
    (o := (AxisSel.affine ops (cstrides a.shape)).1)
    (st' := (AxisSel.affine ops (cstrides a.shape)).2.dropLast)
    (sL := (AxisSel.affine ops (cstrides a.shape)).2.getLast?.getD 0)
    (q := k / (AxisSel.outShape ops).getLast ht) (l := k % (AxisSel.outShape ops).getLast ht) hlen
  unfold affineRowPos at e
  rw [e, ← hst, ← unflattenIndex_eq_dropLast_append ht hk,
    ← index_cert h _ (inBounds_unflattenIndex hk), Int.toNat_natCast]

/-- `setIndexImpl` writes the entries of `v`, broadcast to the selection, at the selected positions
of `a`, in the row-major order of the selection. -/
theorem toArray_setIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndexImpl ops h v hv).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k hk acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          (v.toArray[flatIndex v.shape (broadcastIndex v.shape (unflattenIndex (AxisSel.outShape ops) k))]'(by
            rw [size_toArray]
            exact flatIndex_lt (inBounds_broadcastIndex hv (inBounds_unflattenIndex hk)))))
        a.toArray := by
  unfold setIndexImpl
  split
  · rename_i ht
    have h1 : Shape.size (AxisSel.outShape ops) = 1 := by rw [ht]; rfl
    rw [Nat.fold_congr h1]
    simp only [Nat.fold_succ, Nat.fold_zero]
    have hu : unflattenIndex (AxisSel.outShape ops) 0 = [] := by rw [ht]; rfl
    have hpos := index_cert h [] (by rw [ht]; trivial)
    simp only [dot_nil_left, Int.add_zero] at hpos
    have hp : flatIndex a.shape (AxisSel.source ops []) = (AxisSel.affine ops (cstrides a.shape)).1.toNat := by
      lia
    have hlt := index_pos_lt h ht
    simp only [toArray, setFlat, Storage.toArray_set, Storage.get_eq', hu, hp,
      Array.setIfInBounds_def, ← Storage.size_eq, a.size_buf, hlt, ↓reduceDIte]
    congr 1
    simp [broadcastIndex, broadcastIndexAux]
  · rename_i ht
    simp only [toArray, scatterIndex, Storage.toArray_scatterRows]
    rw [Nat.fold_congr (size_eq_size_dropLast_mul ht)]
    congr 1
    funext k hk acc
    have hk' : k < Shape.size (AxisSel.outShape ops) := by
      rw [size_eq_size_dropLast_mul ht]; exact hk
    rw [affineRowOf_at_index h ht hk']
    congr 1
    simp only [Storage.get_eq']
    congr 1
    rw [bcastPos_bcastRowBase hv.1 ht, ← unflattenIndex_eq_dropLast_append ht hk']

/-- `setIndex` writes the entries of `v`, broadcast to the selection, at the selected positions of
`a`, in the row-major order of the selection. -/
theorem toArray_setIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndex ops h v hv).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k hk acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          (v.toArray[flatIndex v.shape (broadcastIndex v.shape (unflattenIndex (AxisSel.outShape ops) k))]'(by
            rw [size_toArray]
            exact flatIndex_lt (inBounds_broadcastIndex hv (inBounds_unflattenIndex hk)))))
        a.toArray := by
  simp only [setIndex, toArray_scatter, getElem_eq_toArray]

/-- The code of `setIndex` computes `setIndex`. -/
@[csimp] theorem setIndex_eq_setIndexImpl : @setIndex = @setIndexImpl := by
  funext α _ a ops h v hv
  exact ext_iff'.2 ⟨by rw [shape_setIndexImpl]; rfl,
    (toArray_setIndex a ops h v hv).trans (toArray_setIndexImpl a ops h v hv).symm⟩

/-- NumPy's `a[idx] = x` for the resolved basic index `ops` and a scalar `x`: the entries of `a`
selected by `ops` are replaced by `x`. This is the specification; the code is `fillIndexImpl`
(`fillIndex_eq_fillIndexImpl`). -/
@[expose] noncomputable def fillIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) : NDArray α :=
  a.scatter (AxisSel.outShape ops) (AxisSel.source ops) (fun _ hj => AxisSel.inBounds_source h hj)
    fun _ _ => x

/-- `fillIndex`, written in place, row by row, when the buffer of `a` is not shared. -/
@[specialize] def fillIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) : NDArray α :=
  if ht : AxisSel.outShape ops = [] then
    a.setFlat (AxisSel.affine ops (cstrides a.shape)).1.toNat x (index_pos_lt h ht)
  else
    a.scatterIndex ops h ht (fun _ _ => ()) (fun _ _ _ => x)

@[simp] theorem shape_fillIndexImpl (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (x : α) : (a.fillIndexImpl ops h x).shape = a.shape := by
  unfold fillIndexImpl
  split <;> rfl

/-- `fillIndexImpl` writes `x` at the selected positions of `a`. -/
theorem toArray_fillIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) :
    (a.fillIndexImpl ops h x).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k _ acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          x) a.toArray := by
  unfold fillIndexImpl
  split
  · rename_i ht
    have h1 : Shape.size (AxisSel.outShape ops) = 1 := by rw [ht]; rfl
    rw [Nat.fold_congr h1]
    simp only [Nat.fold_succ, Nat.fold_zero]
    have hu : unflattenIndex (AxisSel.outShape ops) 0 = [] := by rw [ht]; rfl
    have hpos := index_cert h [] (by rw [ht]; trivial)
    simp only [dot_nil_left, Int.add_zero] at hpos
    have hp : flatIndex a.shape (AxisSel.source ops []) = (AxisSel.affine ops (cstrides a.shape)).1.toNat := by
      lia
    have hlt := index_pos_lt h ht
    simp only [toArray, setFlat, Storage.toArray_set, hu, hp,
      Array.setIfInBounds_def, ← Storage.size_eq, a.size_buf, hlt, ↓reduceDIte]
  · rename_i ht
    simp only [toArray, scatterIndex, Storage.toArray_scatterRows]
    rw [Nat.fold_congr (size_eq_size_dropLast_mul ht)]
    congr 1
    funext k hk acc
    have hk' : k < Shape.size (AxisSel.outShape ops) := by
      rw [size_eq_size_dropLast_mul ht]; exact hk
    rw [affineRowOf_at_index h ht hk']

/-- `fillIndex` writes `x` at the selected positions of `a`. -/
theorem toArray_fillIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) :
    (a.fillIndex ops h x).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k _ acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          x) a.toArray := by
  simp only [fillIndex, toArray_scatter]

/-- The code of `fillIndex` computes `fillIndex`. -/
@[csimp] theorem fillIndex_eq_fillIndexImpl : @fillIndex = @fillIndexImpl := by
  funext α _ a ops h x
  exact ext_iff'.2 ⟨by rw [shape_fillIndexImpl]; rfl,
    (toArray_fillIndex a ops h x).trans (toArray_fillIndexImpl a ops h x).symm⟩

end Scatter

/-- NumPy's `a[items] = v` for a basic index: the array `a` with the entries selected by `items`
replaced by those of `v`, broadcast to the shape of the selection after removing its extra leading
axes of length `1` (`stripOnes`). Returns an error where NumPy raises: an invalid index, a value that
does not broadcast to the selection, or a value with axes for a full integer index (one integer per
axis), which selects a single entry.

Departure from NumPy: for a full integer index NumPy converts the value to a Python scalar, and
Python's `bool` accepts an array with a single entry of any shape, so a boolean array also accepts
`a[0, 0] = [True]`. Numeric requires a 0-dimensional value for every element type, as NumPy does for
the other data types. -/
@[expose] def setIndex? (a : NDArray α) (items : List IndexItem) (v : NDArray α) :
    Except String (NDArray α) :=
  match h : resolveIndex items a.shape with
  | .error e => .error e
  | .ok ops =>
    if isFullIntIndex items a.ndim && v.ndim != 0 then
      .error "setting an array element with a sequence"
    else if hv : BroadcastsTo (stripOnes v.shape (AxisSel.outShape ops).length)
        (AxisSel.outShape ops) then
      .ok (a.setIndex ops (resolveIndex_valid h)
        (v.reshape (stripOnes v.shape (AxisSel.outShape ops).length) (size_stripOnes _ _)) hv)
    else
      .error s!"could not broadcast input array from shape {v.shape} into shape {AxisSel.outShape ops}"

/-- NumPy's `a[items] = v` for a basic index. Panics where NumPy raises. -/
def setIndex! (a : NDArray α) (items : List IndexItem) (v : NDArray α) : NDArray α :=
  match a.setIndex? items v with
  | .ok b => b
  | .error e => panic! e

/-- NumPy's `a[items] = x` for a basic index and a scalar `x`: the array `a` with the entries selected
by `items` replaced by `x`. Returns an error for an invalid index. -/
@[expose] def fillIndex? (a : NDArray α) (items : List IndexItem) (x : α) :
    Except String (NDArray α) :=
  match h : resolveIndex items a.shape with
  | .error e => .error e
  | .ok ops => .ok (a.fillIndex ops (resolveIndex_valid h) x)

/-- NumPy's `a[items] = x` for a basic index and a scalar `x`. Panics on an invalid index. -/
def fillIndex! (a : NDArray α) (items : List IndexItem) (x : α) : NDArray α :=
  match a.fillIndex? items x with
  | .ok b => b
  | .error e => panic! e

end NDArray

end Numeric
