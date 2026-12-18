/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Split
import all Numeric.NDArray.Split
public import Numeric.Properties.NDArray.AdvancedIndex
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Index
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort
import all Numeric.NDArray.AdvancedIndex

/-!
# Properties of `Numeric.NDArray.Split`

* A piece: `shape_sliceAxis`, `getElem_sliceAxis` (the entries of `a` shifted along the axis).
* NumPy's sections: `length_sectionPoints`, `sectionPoints_sub` (piece `i` has `n / s + 1` entries
  for `i < n % s`, `n / s` after), `sectionPoints_of_dvd`.
* When splits succeed: `isSome_arraySplit?_iff` (a valid axis and, for a number of sections, a
  positive one), `isSome_split?_iff` (also dividing the length of the axis);
  `arraySplit?_of_split?`: `split?` is `array_split?` when it succeeds; `arraySplit!_eq`, `split!_eq`.
* The pieces of `array_split?` along the axis `k`, between the division points `splitPoints`:
  `length_of_arraySplit?`, `shape_of_arraySplit?`, `getElem_of_arraySplit?` (piece `i` has the
  entries of `a` from the division point `i` along `k`). For `split?` into `s` sections:
  `length_of_split?_count` (`s` pieces), `shape_of_split?_count` (`n / s` entries along `k`),
  `getElem_of_split?_count` (piece `i` starts at `i * (n / s)`).
* `hsplit?`, `vsplit?`, `dsplit?`: `split?` along the axis NumPy chooses, and `none` for too few
  axes (`hsplit?_of_ndim_eq_zero`, `hsplit?_of_ndim_eq_one`, `hsplit?_of_one_lt_ndim`,
  `vsplit?_of_ndim_lt`, `vsplit?_of_le_ndim`, `dsplit?_of_ndim_lt`, `dsplit?_of_le_ndim`).
-/

public section

universe u

namespace Numeric

open Shape

@[simp] theorem length_sectionPoints (n s : Nat) : (sectionPoints n s).length = s + 1 := by
  simp [sectionPoints]

theorem getElem_sectionPoints (n s i : Nat) (hi : i < (sectionPoints n s).length) :
    (sectionPoints n s)[i] = i * (n / s) + min i (n % s) := by
  simp [sectionPoints]

/-- NumPy's sections: piece `i` has `n / s + 1` entries for `i < n % s`, and `n / s` after. -/
theorem sectionPoints_sub (n s i : Nat) (hi : i + 1 < (sectionPoints n s).length) :
    (sectionPoints n s)[i + 1] - (sectionPoints n s)[i] =
      n / s + if i < n % s then 1 else 0 := by
  rw [getElem_sectionPoints, getElem_sectionPoints, Nat.succ_mul]
  split <;> lia

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_sliceAxis (a : NDArray α) (k : Nat) (hk : k < a.ndim) (start len : Nat)
    (h : start + len ≤ a.shape.getD k 0) :
    (a.sliceAxis k hk start len h).shape = a.shape.take k ++ (len :: a.shape.drop (k + 1)) := by
  simp [sliceAxis, takeShape, rangeIndices]

/-- The source of an entry of a piece is inside `a`. -/
theorem inBounds_slice_source {s : Shape} {k start len : Nat} (hk : k < s.length)
    (h : start + len ≤ s.getD k 0) {j : List Nat} (hj : InBounds j (s.take k ++ (len :: s.drop (k + 1)))) :
    InBounds (j.take k ++ (start + j.getD k 0) :: j.drop (k + 1)) s := by
  have hjl := hj.length_eq
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at hjl
  have hlen : k < j.length := by lia
  have hl : (j.take k).length = (s.take k).length := by simp only [List.length_take]; lia
  have hjk : j.drop k = j.getD k 0 :: j.drop (k + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.drop_eq_getElem_cons hlen
  have hj' := hj
  rw [← List.take_append_drop k j, hjk] at hj'
  have h1 := hj'.append_left hl
  have h2 := hj'.append_right hl
  have hs : s = s.take k ++ (s.getD k 0 :: s.drop (k + 1)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [hs]
  exact inBounds_append h1 ⟨by have := h2.1; lia, h2.2⟩

/-- The entry of a piece at `j` is the entry of `a` at `j` shifted by `start` along the axis `k`. -/
theorem getElem_sliceAxis (a : NDArray α) (k : Nat) (hk : k < a.ndim) (start len : Nat)
    (h : start + len ≤ a.shape.getD k 0) (j : List Nat)
    (hj : InBounds j (a.sliceAxis k hk start len h).shape) :
    (a.sliceAxis k hk start len h)[j] =
      a[j.take k ++ (start + j.getD k 0) :: j.drop (k + 1)]'(inBounds_slice_source hk h
        (by simpa using hj)) := by
  have e : a.sliceAxis k hk start len h =
      a.take (rangeIndices start len) k hk (rangeIndices_valid h) := rfl
  rw [getElem_of_eq e, getElem_take]
  have hj' : InBounds j (a.shape.take k ++ (len :: a.shape.drop (k + 1))) := by simpa using hj
  have hjl := hj'.length_eq
  have hk' : k < a.shape.length := hk
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at hjl
  have hlen : k < j.length := by lia
  have hjk : j.drop k = j.getD k 0 :: j.drop (k + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.drop_eq_getElem_cons hlen
  have hn : (rangeIndices start len).ndim = 1 := by simp [rangeIndices, ndim]
  apply getElem_congr
  simp only [hn, hjk, List.take_succ_cons, List.take_zero]
  congr 2
  rw [getElem_eq_toArray]
  simp only [rangeIndices, toArray_ofArray, Array.getElem_ofFn]
  have hf : ∀ (x : Nat) (s : Shape) (hs : s = [len]), flatIndex s [x] = x := by
    intro x s hs; subst hs; simp [flatIndex]
  simp only [wrapIndex, hf _ _ (shape_ofArray _ _ _)]
  push_cast
  generalize j.getD k 0 = m
  split <;> lia

/-- The number of pieces between division points. -/
@[simp] theorem length_piecesBetween (a : NDArray α) (k : Nat) (hk : k < a.ndim) :
    ∀ (ps : List Nat) (h : ∀ p ∈ ps, p ≤ a.shape.getD k 0),
      (a.piecesBetween k hk ps h).length = ps.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: rest, h => by
    rw [piecesBetween, List.length_cons, length_piecesBetween a k hk (q :: rest)]
    simp

/-- Piece `i` lies between the division points `i` and `i + 1`. -/
theorem getElem_piecesBetween (a : NDArray α) (k : Nat) (hk : k < a.ndim) :
    ∀ (ps : List Nat) (h : ∀ p ∈ ps, p ≤ a.shape.getD k 0) (i : Nat)
      (hi : i < (a.piecesBetween k hk ps h).length),
      (a.piecesBetween k hk ps h)[i] =
        a.sliceAxis k hk (ps[i]'(by simp at hi; lia)) (ps[i + 1]'(by simp at hi; lia) -
          ps[i]'(by simp at hi; lia)) (by
            have hx : i + 1 < ps.length := by simp at hi; lia
            have h1 := h _ (List.getElem_mem hx)
            have h0 := h _ (List.getElem_mem (show i < ps.length by lia))
            lia)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | p :: q :: rest, h, 0, _ => rfl
  | p :: q :: rest, h, i + 1, hi =>
    getElem_piecesBetween a k hk (q :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx)) i
      (by simp at hi ⊢; lia)

/-- `array_split` into `s > 0` sections: the pieces between NumPy's division points. -/
theorem arraySplit?_count (a : NDArray α) {s : Nat} {axis : Int} {k : Nat}
    (h : normalizeAxis a.ndim axis = some k) (hs : 0 < s) :
    a.arraySplit? (.count s) axis =
      some (a.piecesBetween k (normalizeAxis_lt h) (sectionPoints (a.shape.getD k 0) s)
        sectionPoints_le) := by
  unfold arraySplit?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i k' h'
    have : k' = k := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [show s ≠ 0 by lia, ↓reduceIte]

/-- `array_split` at division points: the pieces between `0`, the clamped points, and the length. -/
theorem arraySplit?_points (a : NDArray α) {ps : List Int} {axis : Int} {k : Nat}
    (h : normalizeAxis a.ndim axis = some k) :
    a.arraySplit? (.points ps) axis =
      some (a.piecesBetween k (normalizeAxis_lt h) (splitBounds (a.shape.getD k 0) ps)
        splitBounds_le) := by
  unfold arraySplit?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i k' h'
    have : k' = k := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl

/-- `split` into sections is `array_split` when the number of sections divides the length. -/
theorem split?_count (a : NDArray α) {s : Nat} {axis : Int} {k : Nat}
    (h : normalizeAxis a.ndim axis = some k) :
    a.split? (.count s) axis =
      if 0 < s ∧ a.shape.getD k 0 % s = 0 then a.arraySplit? (.count s) axis else none := by
  unfold split?
  rw [h]

/-- `split` at division points is `array_split`. -/
theorem split?_points (a : NDArray α) (ps : List Int) (axis : Int) :
    a.split? (.points ps) axis = a.arraySplit? (.points ps) axis := by
  rfl

/-! ### When splits succeed -/

/-- `array_split` fails on an invalid axis. -/
theorem arraySplit?_eq_none_of_axis (a : NDArray α) (sections : Sections) {axis : Int}
    (h : normalizeAxis a.ndim axis = none) : a.arraySplit? sections axis = none := by
  unfold arraySplit?
  split
  · rfl
  · rename_i k h'; rw [h] at h'; cases h'

/-- `array_split` into `0` sections fails. -/
theorem arraySplit?_count_zero (a : NDArray α) (axis : Int) : a.arraySplit? (.count 0) axis = none := by
  unfold arraySplit?
  split
  · rfl
  · simp

/-- `array_split` succeeds exactly when the axis is valid and the number of sections, if given, is
positive. -/
theorem isSome_arraySplit?_iff (a : NDArray α) (sections : Sections) (axis : Int) :
    (a.arraySplit? sections axis).isSome ↔
      (normalizeAxis a.ndim axis).isSome ∧ ∀ s, sections = .count s → 0 < s := by
  cases hk : normalizeAxis a.ndim axis with
  | none => simp [arraySplit?_eq_none_of_axis a sections hk]
  | some k =>
    cases sections with
    | count s =>
      by_cases hs : s = 0
      · subst hs; simp [arraySplit?_count_zero]
      · simp [arraySplit?_count a hk (Nat.pos_of_ne_zero hs), Nat.pos_of_ne_zero hs]
    | points ps => simp [arraySplit?_points a hk]

/-- `split` fails on an invalid axis. -/
theorem split?_eq_none_of_axis (a : NDArray α) (sections : Sections) {axis : Int}
    (h : normalizeAxis a.ndim axis = none) : a.split? sections axis = none := by
  cases sections with
  | count s => unfold split?; rw [h]
  | points ps => rw [split?_points, arraySplit?_eq_none_of_axis a _ h]

/-- `split` succeeds exactly when the axis is valid and the number of sections, if given, is positive
and divides the length of the axis, as NumPy requires. -/
theorem isSome_split?_iff (a : NDArray α) (sections : Sections) (axis : Int) :
    (a.split? sections axis).isSome ↔ ∃ k, normalizeAxis a.ndim axis = some k ∧
      ∀ s, sections = .count s → 0 < s ∧ a.shape.getD k 0 % s = 0 := by
  cases hk : normalizeAxis a.ndim axis with
  | none => simp [split?_eq_none_of_axis a sections hk]
  | some k =>
    cases sections with
    | count s =>
      rw [split?_count a hk]
      split
      · rename_i hs
        simp only [arraySplit?_count a hk hs.1, Option.isSome_some, true_iff]
        exact ⟨k, rfl, fun s' hs' => by cases hs'; exact hs⟩
      · rename_i hs
        simp only [Option.isSome_none, Bool.false_eq_true, Option.some.injEq, Sections.count.injEq,
          forall_eq', exists_eq_left', false_iff]
        exact hs
    | points ps => simp [split?_points, arraySplit?_points a hk]

/-- `split` is `array_split` when it succeeds. -/
theorem arraySplit?_of_split? {a : NDArray α} {sections : Sections} {axis : Int}
    {ps : List (NDArray α)} (h : a.split? sections axis = some ps) :
    a.arraySplit? sections axis = some ps := by
  cases sections with
  | points _ => rwa [split?_points] at h
  | count s =>
    cases hk : normalizeAxis a.ndim axis with
    | none => rw [split?_eq_none_of_axis a _ hk] at h; cases h
    | some k =>
      rw [split?_count a hk] at h
      split at h
      · exact h
      · cases h

/-- `array_split!` is `array_split?` when it succeeds. -/
theorem arraySplit!_eq {a : NDArray α} {sections : Sections} {axis : Int} {ps : List (NDArray α)}
    (h : a.arraySplit? sections axis = some ps) : a.arraySplit! sections axis = ps := by
  unfold arraySplit!; rw [h]; rfl

/-- `split!` is `split?` when it succeeds. -/
theorem split!_eq {a : NDArray α} {sections : Sections} {axis : Int} {ps : List (NDArray α)}
    (h : a.split? sections axis = some ps) : a.split! sections axis = ps := by
  unfold split!; rw [h]; rfl

/-! ### The pieces of a split -/

/-- The division points of a split of `n` entries: NumPy's sections, or `0`, the clamped points and
`n`. -/
@[expose] def splitPoints (n : Nat) : Sections → List Nat
  | .count s => sectionPoints n s
  | .points ps => splitBounds n ps

theorem splitPoints_le {n : Nat} : (sections : Sections) → ∀ p ∈ splitPoints n sections, p ≤ n
  | .count _ => sectionPoints_le
  | .points _ => splitBounds_le

theorem arraySplit?_eq_piecesBetween {a : NDArray α} {sections : Sections} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.arraySplit? sections axis = some ps) :
    ps = a.piecesBetween k (normalizeAxis_lt hk) (splitPoints (a.shape.getD k 0) sections)
      (splitPoints_le sections) := by
  cases sections with
  | count s =>
    by_cases hs : s = 0
    · subst hs; rw [arraySplit?_count_zero] at h; cases h
    · rw [arraySplit?_count a hk (Nat.pos_of_ne_zero hs), Option.some.injEq] at h
      exact h.symm
  | points q =>
    rw [arraySplit?_points a hk, Option.some.injEq] at h
    exact h.symm

/-- The number of pieces of `array_split`: one less than the number of division points (`s` pieces
for `s` sections, one more than the number of points). -/
theorem length_of_arraySplit? {a : NDArray α} {sections : Sections} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.arraySplit? sections axis = some ps) :
    ps.length = (splitPoints (a.shape.getD k 0) sections).length - 1 := by
  rw [arraySplit?_eq_piecesBetween hk h, length_piecesBetween]

/-- The shape of piece `i` of `array_split` along the axis `k`: the shape of `a`, with the distance
between the division points `i` and `i + 1` along `k`. -/
theorem shape_of_arraySplit? {a : NDArray α} {sections : Sections} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.arraySplit? sections axis = some ps) (i : Nat) (hi : i < ps.length) :
    ps[i].shape = a.shape.set k ((splitPoints (a.shape.getD k 0) sections)[i + 1]'(by
        rw [length_of_arraySplit? hk h] at hi; lia) -
      (splitPoints (a.shape.getD k 0) sections)[i]'(by
        rw [length_of_arraySplit? hk h] at hi; lia)) := by
  have e := arraySplit?_eq_piecesBetween hk h
  subst e
  rw [getElem_piecesBetween, shape_sliceAxis, List.set_eq_take_append_cons_drop]
  simp [show k < a.shape.length from normalizeAxis_lt hk]

/-- A valid multi-index of `s.set k L`, shifted by `start` along `k`, is a valid multi-index of `s`
when `start + L` is at most the length of the axis `k`. -/
theorem inBounds_set_add {s : Shape} {k L start : Nat} (hk : k < s.length) (hL : start + L ≤ s.getD k 0)
    {j : List Nat} (hj : InBounds j (s.set k L)) : InBounds (j.set k (start + j.getD k 0)) s := by
  have hjl : k < j.length := by rw [hj.length_eq, List.length_set]; exact hk
  rw [List.set_eq_take_append_cons_drop] at hj ⊢
  simp only [hk, hjl, ↓reduceIte] at hj ⊢
  exact inBounds_slice_source hk hL hj

theorem splitPoints_add_le {n : Nat} {sections : Sections} {i : Nat}
    (hi : i + 1 < (splitPoints n sections).length) :
    (splitPoints n sections)[i] + ((splitPoints n sections)[i + 1] - (splitPoints n sections)[i]) ≤ n := by
  have h1 := splitPoints_le sections _ (List.getElem_mem hi)
  have h0 := splitPoints_le sections _ (List.getElem_mem (show i < (splitPoints n sections).length by lia))
  lia

theorem inBounds_of_getElem_arraySplit? {a : NDArray α} {sections : Sections} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.arraySplit? sections axis = some ps) (i : Nat) (hi : i < ps.length) (j : List Nat)
    (hj : InBounds j ps[i].shape) :
    InBounds (j.set k ((splitPoints (a.shape.getD k 0) sections)[i]'(by
        rw [length_of_arraySplit? hk h] at hi; lia) + j.getD k 0)) a.shape := by
  rw [shape_of_arraySplit? hk h] at hj
  exact inBounds_set_add (normalizeAxis_lt hk) (splitPoints_add_le (by
    rw [length_of_arraySplit? hk h] at hi; lia)) hj

/-- The entries of piece `i` of `array_split` along the axis `k`: the entry at `j` is the entry of
`a` at `j` shifted along `k` by the division point `i`. -/
theorem getElem_of_arraySplit? {a : NDArray α} {sections : Sections} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.arraySplit? sections axis = some ps) (i : Nat) (hi : i < ps.length) (j : List Nat)
    (hj : InBounds j ps[i].shape) :
    ps[i][j] = a[j.set k ((splitPoints (a.shape.getD k 0) sections)[i]'(by
        rw [length_of_arraySplit? hk h] at hi; lia) + j.getD k 0)]'(
      inBounds_of_getElem_arraySplit? hk h i hi j hj) := by
  have e := arraySplit?_eq_piecesBetween hk h
  subst e
  rw [getElem_of_eq (getElem_piecesBetween a k _ _ _ i hi), getElem_sliceAxis]
  apply getElem_congr
  have hj' := hj
  rw [shape_of_arraySplit? hk h] at hj'
  have hk' : k < a.shape.length := normalizeAxis_lt hk
  have hjl : k < j.length := by rw [hj'.length_eq, List.length_set]; exact hk'
  rw [List.set_eq_take_append_cons_drop]
  simp only [hjl, ↓reduceIte]

/-- With `s` sections that divide the length `n` of the axis, as `split` requires, piece `i` has
`n / s` entries along the axis, starting at `i * (n / s)`. -/
theorem sectionPoints_of_dvd {n s : Nat} (hs : n % s = 0) (i : Nat) (hi : i < (sectionPoints n s).length) :
    (sectionPoints n s)[i] = i * (n / s) := by
  rw [getElem_sectionPoints, hs]
  simp

theorem split?_count_ok {a : NDArray α} {s : Nat} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.split? (.count s) axis = some ps) : 0 < s ∧ a.shape.getD k 0 % s = 0 := by
  obtain ⟨k', hk', hs⟩ := (isSome_split?_iff a (.count s) axis).1 (by rw [h]; rfl)
  rw [hk] at hk'
  cases hk'
  exact hs s rfl

/-- `split` into `s` sections gives `s` pieces. -/
theorem length_of_split?_count {a : NDArray α} {s : Nat} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.split? (.count s) axis = some ps) : ps.length = s := by
  rw [length_of_arraySplit? hk (arraySplit?_of_split? h)]
  simp [splitPoints]

/-- The shape of piece `i` of `split` into `s` sections along the axis `k` of length `n`: the shape
of `a` with `n / s` entries along `k`. -/
theorem shape_of_split?_count {a : NDArray α} {s : Nat} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.split? (.count s) axis = some ps) (i : Nat) (hi : i < ps.length) :
    ps[i].shape = a.shape.set k (a.shape.getD k 0 / s) := by
  rw [shape_of_arraySplit? hk (arraySplit?_of_split? h)]
  have hs := split?_count_ok hk h
  simp only [splitPoints]
  rw [sectionPoints_sub]
  simp only [hs.2, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]

/-- The entries of piece `i` of `split` into `s` sections along the axis `k` of length `n`: the
entry at `j` is the entry of `a` at `j` shifted by `i * (n / s)` along `k`. -/
theorem getElem_of_split?_count {a : NDArray α} {s : Nat} {axis : Int} {k : Nat}
    {ps : List (NDArray α)} (hk : normalizeAxis a.ndim axis = some k)
    (h : a.split? (.count s) axis = some ps) (i : Nat) (hi : i < ps.length) (j : List Nat)
    (hj : InBounds j ps[i].shape) :
    ps[i][j] = a[j.set k (i * (a.shape.getD k 0 / s) + j.getD k 0)]'(by
      have := inBounds_of_getElem_arraySplit? hk (arraySplit?_of_split? h) i hi j hj
      simp only [splitPoints] at this
      rwa [sectionPoints_of_dvd (split?_count_ok hk h).2] at this) := by
  rw [getElem_of_arraySplit? hk (arraySplit?_of_split? h)]
  apply getElem_congr
  simp only [splitPoints]
  rw [sectionPoints_of_dvd (split?_count_ok hk h).2]

/-! ### `hsplit`, `vsplit` and `dsplit` -/

/-- `hsplit` fails on a 0-dimensional array. -/
theorem hsplit?_of_ndim_eq_zero {a : NDArray α} (h : a.ndim = 0) (sections : Sections) :
    a.hsplit? sections = none := by
  simp [hsplit?, h]

/-- `hsplit` of a 1-dimensional array splits along its only axis. -/
theorem hsplit?_of_ndim_eq_one {a : NDArray α} (h : a.ndim = 1) (sections : Sections) :
    a.hsplit? sections = a.split? sections 0 := by
  simp [hsplit?, h]

/-- `hsplit` of an array with at least two axes splits along the second axis. -/
theorem hsplit?_of_one_lt_ndim {a : NDArray α} (h : 1 < a.ndim) (sections : Sections) :
    a.hsplit? sections = a.split? sections 1 := by
  simp [hsplit?, h, show a.ndim ≠ 0 by lia]

/-- `vsplit` fails on an array with fewer than two axes. -/
theorem vsplit?_of_ndim_lt {a : NDArray α} (h : a.ndim < 2) (sections : Sections) :
    a.vsplit? sections = none := by
  simp [vsplit?, h]

/-- `vsplit` of an array with at least two axes splits along the first axis. -/
theorem vsplit?_of_le_ndim {a : NDArray α} (h : 2 ≤ a.ndim) (sections : Sections) :
    a.vsplit? sections = a.split? sections 0 := by
  simp [vsplit?, show ¬ a.ndim < 2 by lia]

/-- `dsplit` fails on an array with fewer than three axes. -/
theorem dsplit?_of_ndim_lt {a : NDArray α} (h : a.ndim < 3) (sections : Sections) :
    a.dsplit? sections = none := by
  simp [dsplit?, h]

/-- `dsplit` of an array with at least three axes splits along the third axis. -/
theorem dsplit?_of_le_ndim {a : NDArray α} (h : 3 ≤ a.ndim) (sections : Sections) :
    a.dsplit? sections = a.split? sections 2 := by
  simp [dsplit?, show ¬ a.ndim < 3 by lia]

end NDArray

end Numeric
