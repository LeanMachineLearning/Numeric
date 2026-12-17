/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Dims
import all Numeric.NDArray.Dims
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Statistics

/-!
# Properties of `Numeric.NDArray.Dims`

The theorems about the definitions of `Numeric.NDArray.Dims`: `atLeast1d`, `atLeast2d`, `atLeast3d` and `ravel`
reshape (same entries in the same order), `swapaxes` exchanges two coordinates of the multi-index,
and the stacking functions are `concat?` of the reshaped arrays.

## Main theorems

* `getElem_atLeast1d`, `getElem_atLeast2d`, `getElem_atLeast3d`, `getElem_ravel`: the entry at `i`
  is the entry of `a` at `i` without the axes of length `1` that were added.
* `getElem_swapaxes`, `isSome_swapaxes?`.
* `getElem_concat_map`: the entries of a concatenation of reshaped arrays, as entries of the original
  arrays.
* For each of `vstack?`, `hstack?`, `dstack?` and `columnStack?`: `isSome_*` (it succeeds exactly when
  the reshaped shapes agree outside the axis of concatenation), `shape_of_*_eq_some` and
  `getElem_of_*_eq_some` (the entry at `j` is an entry of one of the arrays, found by `locate` along
  the axis of concatenation).
-/

public section

universe u

namespace Numeric

open Shape

theorem idxOf_swapPerm {n i j m : Nat} (hi : i < n) (hj : j < n) (hm : m < n) :
    (swapPerm n i j).idxOf m = swapIndex i j m := by
  have hl : swapIndex i j m < (swapPerm n i j).length := by
    simp only [swapPerm, List.length_map, List.length_range]
    exact swapIndex_lt hi hj hm
  have he : (swapPerm n i j)[swapIndex i j m] = m := by
    simp [swapPerm]
  conv => lhs; rw [← he]
  exact (nodup_swapPerm n i j).idxOf_getElem _ hl

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_atLeast1d (a : NDArray α) : a.atLeast1d.shape = atLeast1dShape a.shape := by
  unfold atLeast1d
  split
  · rename_i h
    have : a.shape = [] := List.eq_nil_of_length_eq_zero h
    simp only [shape_reshape, this]
    rfl
  · rename_i h
    cases hs : a.shape with
    | nil => exact absurd (by simp [ndim, hs]) h
    | cons _ _ => rfl
@[simp] theorem shape_atLeast2d (a : NDArray α) : a.atLeast2d.shape = atLeast2dShape a.shape := by rfl
@[simp] theorem shape_atLeast3d (a : NDArray α) : a.atLeast3d.shape = atLeast3dShape a.shape := by rfl
@[simp] theorem shape_ravel (a : NDArray α) : a.ravel.shape = [a.shape.size] := by rfl

/-- `atLeast1d`, `atLeast2d`, `atLeast3d` and `ravel` keep the entries in row-major order. -/
@[simp] theorem toArray_atLeast1d (a : NDArray α) : a.atLeast1d.toArray = a.toArray := by
  unfold atLeast1d
  split <;> first | rfl | exact toArray_reshape ..
@[simp] theorem toArray_atLeast2d (a : NDArray α) : a.atLeast2d.toArray = a.toArray :=
  toArray_reshape ..
@[simp] theorem toArray_atLeast3d (a : NDArray α) : a.atLeast3d.toArray = a.toArray :=
  toArray_reshape ..
@[simp] theorem toArray_ravel (a : NDArray α) : a.ravel.toArray = a.toArray := by
  simp [ravel, flatten]

/-- Axis `m` of `swapaxes` is axis `swapIndex i j m` of `a`. -/
@[simp] theorem shape_swapaxes (a : NDArray α) (i j : Nat) (hi : i < a.ndim) (hj : j < a.ndim) :
    (a.swapaxes i j hi hj).shape = (List.range a.ndim).map fun m => a.shape.getD (swapIndex i j m) 0 := by
  simp [swapaxes, permuteShape, swapPerm]

/-- The entry of `swapaxes` at `k` is the entry of `a` at `k` with coordinates `i` and `j`
exchanged. -/
theorem getElem_swapaxes (a : NDArray α) (i j : Nat) (hi : i < a.ndim) (hj : j < a.ndim)
    (k : List Nat) (hk : InBounds k (a.swapaxes i j hi hj).shape) :
    (a.swapaxes i j hi hj)[k] =
      a[(List.range a.ndim).map fun m => k.getD (swapIndex i j m) 0]'(by
        have h := inBounds_permuteSource (isPermutation_swapPerm hi hj) (j := k) (by
          simpa [swapaxes, ndim] using hk)
        have he : permuteSource (swapPerm a.ndim i j) a.shape.length k =
            (List.range a.ndim).map fun m => k.getD (swapIndex i j m) 0 := by
          apply List.map_congr_left
          intro m hm
          rw [idxOf_swapPerm hi hj (List.mem_range.mp hm)]
        rw [← he]; exact h) := by
  have e : a.swapaxes i j hi hj = a.permuteDims (swapPerm a.ndim i j) (isPermutation_swapPerm hi hj) :=
    by rfl
  rw [getElem_of_eq e, getElem_permuteDims]
  apply getElem_congr
  apply List.map_congr_left
  intro m hm
  rw [idxOf_swapPerm hi hj (List.mem_range.mp hm)]

theorem swapaxes?_eq (a : NDArray α) {axis1 axis2 : Int} {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j) :
    a.swapaxes? axis1 axis2 =
      some (a.swapaxes i j (normalizeAxis_lt h1) (normalizeAxis_lt h2)) := by
  unfold swapaxes?
  split
  · rename_i i' j' h1' h2'
    rw [h1] at h1'; rw [h2] at h2'
    cases h1'; cases h2'
    rfl
  · rename_i hne
    exact absurd h2 (hne i j h1)

theorem swapaxes?_eq_none (a : NDArray α) {axis1 axis2 : Int}
    (h : normalizeAxis a.ndim axis1 = none ∨ normalizeAxis a.ndim axis2 = none) :
    a.swapaxes? axis1 axis2 = none := by
  unfold swapaxes?
  split
  · rename_i h1 h2
    rcases h with h | h
    · rw [h] at h1; cases h1
    · rw [h] at h2; cases h2
  · rfl

/-- `swapaxes?` succeeds exactly on two axes of `a`, possibly negative. -/
theorem isSome_swapaxes? (a : NDArray α) (axis1 axis2 : Int) :
    (a.swapaxes? axis1 axis2).isSome ↔
      (normalizeAxis a.ndim axis1).isSome ∧ (normalizeAxis a.ndim axis2).isSome := by
  cases h1 : normalizeAxis a.ndim axis1 with
  | none => simp [swapaxes?_eq_none a (Or.inl h1)]
  | some i =>
    cases h2 : normalizeAxis a.ndim axis2 with
    | none => simp [swapaxes?_eq_none a (Or.inr h2)]
    | some j => simp [swapaxes?_eq a h1 h2]

/-- The entry of `ravel` at position `i` is the entry of `a` at row-major position `i`. -/
@[simp] theorem getElem_ravel (a : NDArray α) (j : List Nat) (hj : InBounds j a.ravel.shape) :
    a.ravel[j] = a[unflattenIndex a.shape (j.headD 0)]'(inBounds_unflattenIndex
      (headD_lt_of_inBounds_singleton (by simpa using hj))) :=
  getElem_flatten a j hj

/-- `vstack` is the concatenation of the arrays made at least 2-dimensional along the first axis. -/
theorem vstack?_eq (as : List (NDArray α)) : vstack? as = concat? (as.map atLeast2d) (some 0) := by rfl

/-- `dstack` is the concatenation of the arrays made at least 3-dimensional along the third axis. -/
theorem dstack?_eq (as : List (NDArray α)) : dstack? as = concat? (as.map atLeast3d) (some 2) := by rfl

/-- `hstack` concatenates along the first axis if the arrays are 1-dimensional, along the second
otherwise. -/
theorem hstack?_cons (a : NDArray α) (as : List (NDArray α)) :
    hstack? (a :: as) =
      concat? ((a :: as).map atLeast1d) (some (if a.atLeast1d.ndim = 1 then 0 else 1)) := by
  rfl

theorem hstack?_nil : hstack? ([] : List (NDArray α)) = none := by rfl

/-- `column_stack` concatenates along the second axis, 0- and 1-dimensional arrays as columns. -/
theorem columnStack?_eq (as : List (NDArray α)) :
    columnStack? as = concat? (as.map fun a => a.reshape (columnShape a.shape) (by simp)) (some 1) := by
  rfl

/-- Dropping the leading axes that `atleast_2d` adds gives a multi-index of `s` at the same
row-major position. -/
theorem inBounds_drop_atLeast2dShape {s : Shape} {i : List Nat} (hi : InBounds i (atLeast2dShape s)) :
    InBounds (i.drop (2 - s.length)) s ∧
      flatIndex (atLeast2dShape s) i = flatIndex s (i.drop (2 - s.length)) := by
  match s, i, hi with
  | [], [x, y], hi =>
    have hx : x = 0 := by have := hi.1; simp at this; lia
    have hy : y = 0 := by have := hi.2.1; simp at this; lia
    subst hx; subst hy; simp [atLeast2dShape]
  | [n], [x, y], hi =>
    have : x = 0 := by have := hi.1; lia
    subst this
    exact ⟨hi.2, by simp [atLeast2dShape]⟩
  | n :: m :: s, i, hi =>
    simp only [List.length_cons, show 2 - (s.length + 1 + 1) = 0 by lia, List.drop_zero]
    exact ⟨hi, rfl⟩

/-- The entry of `atLeast2d a` at `i` is the entry of `a` at `i` without the leading axes that
`atleast_2d` adds. -/
@[simp] theorem getElem_atLeast2d (a : NDArray α) (i : List Nat) (hi : InBounds i a.atLeast2d.shape) :
    a.atLeast2d[i] = a[i.drop (2 - a.ndim)]'(inBounds_drop_atLeast2dShape (by simpa using hi)).1 :=
  getElem_reshape_of_flatIndex_eq _ _ _ _ _ _ (inBounds_drop_atLeast2dShape (by simpa using hi)).2

/-- Dropping the axis that `atLeast1d` adds gives a multi-index of `s` at the same row-major
position. -/
theorem inBounds_drop_atLeast1dShape {s : Shape} {i : List Nat} (hi : InBounds i (atLeast1dShape s)) :
    InBounds (i.drop (1 - s.length)) s ∧
      flatIndex (atLeast1dShape s) i = flatIndex s (i.drop (1 - s.length)) := by
  match s, i, hi with
  | [], [x], hi =>
    have hx : x = 0 := by have := hi.1; simp at this; lia
    subst hx; simp [atLeast1dShape]
  | n :: s, i, hi =>
    simp only [List.length_cons, show 1 - (s.length + 1) = 0 by lia, List.drop_zero]
    exact ⟨hi, rfl⟩

/-- The entry of `atLeast1d a` at `i` is the entry of `a` at `i` without the axis that `atLeast1d`
adds to a 0-dimensional array. -/
@[simp] theorem getElem_atLeast1d (a : NDArray α) (i : List Nat) (hi : InBounds i a.atLeast1d.shape) :
    a.atLeast1d[i] = a[i.drop (1 - a.ndim)]'(inBounds_drop_atLeast1dShape (by simpa using hi)).1 := by
  have hi' : InBounds i (atLeast1dShape a.shape) := by simpa using hi
  unfold atLeast1d
  split
  · rename_i h
    have hs : a.shape = [] := List.eq_nil_of_length_eq_zero h
    apply getElem_reshape_of_flatIndex_eq
    have := (inBounds_drop_atLeast1dShape hi').2
    simp only [hs] at this
    simpa [hs, atLeast1dShape] using this
  · rename_i h
    have hs : 1 - a.ndim = 0 := by lia
    exact getElem_congr (by rw [hs, List.drop_zero]) _

/-- The multi-index of `a`, with `n` axes, at the multi-index `i` of `atLeast3d a`: the axes of
length `1` that `atleast_3d` adds are dropped. -/
@[expose] def atLeast3dIndex (n : Nat) (i : List Nat) : List Nat :=
  if n = 1 then [i.getD 1 0] else i.take n

/-- `atLeast3dIndex` gives a multi-index of `s` at the same row-major position. -/
theorem inBounds_atLeast3dIndex {s : Shape} {i : List Nat} (hi : InBounds i (atLeast3dShape s)) :
    InBounds (atLeast3dIndex s.length i) s ∧
      flatIndex (atLeast3dShape s) i = flatIndex s (atLeast3dIndex s.length i) := by
  match s, i, hi with
  | [], [x, y, z], hi =>
    have hx : x = 0 := by have := hi.1; simp at this; lia
    have hy : y = 0 := by have := hi.2.1; simp at this; lia
    have hz : z = 0 := by have := hi.2.2.1; simp at this; lia
    subst hx; subst hy; subst hz; simp [atLeast3dShape, atLeast3dIndex]
  | [n], [x, y, z], hi =>
    have hx : x = 0 := by have := hi.1; simp at this; lia
    have hz : z = 0 := by have := hi.2.2.1; simp at this; lia
    subst hx; subst hz
    exact ⟨⟨hi.2.1, trivial⟩, by simp [atLeast3dShape, atLeast3dIndex]⟩
  | [m, n], [x, y, z], hi =>
    have hz : z = 0 := by have := hi.2.2.1; simp at this; lia
    subst hz
    exact ⟨⟨hi.1, hi.2.1, trivial⟩, by simp [atLeast3dShape, atLeast3dIndex]⟩
  | m :: n :: p :: s, i, hi =>
    have hi' : InBounds i (m :: n :: p :: s) := hi
    have hl : i.length = s.length + 3 := by rw [hi'.length_eq]; simp
    simp only [atLeast3dIndex, List.length_cons, show s.length + 1 + 1 + 1 ≠ 1 by lia, ↓reduceIte,
      List.take_of_length_le (show i.length ≤ s.length + 1 + 1 + 1 by lia)]
    exact ⟨hi, rfl⟩

/-- The entry of `atLeast3d a` at `i` is the entry of `a` at `i` without the axes that
`atleast_3d` adds. -/
@[simp] theorem getElem_atLeast3d (a : NDArray α) (i : List Nat) (hi : InBounds i a.atLeast3d.shape) :
    a.atLeast3d[i] = a[atLeast3dIndex a.ndim i]'(inBounds_atLeast3dIndex (by simpa using hi)).1 :=
  getElem_reshape_of_flatIndex_eq _ _ _ _ _ _ (inBounds_atLeast3dIndex (by simpa using hi)).2

/-- The first `s.length` coordinates of a multi-index of `columnShape s` are a multi-index of `s`
at the same row-major position. -/
theorem inBounds_take_columnShape {s : Shape} {i : List Nat} (hi : InBounds i (columnShape s)) :
    InBounds (i.take s.length) s ∧ flatIndex (columnShape s) i = flatIndex s (i.take s.length) := by
  match s, i, hi with
  | [], [x, y], hi =>
    have hx : x = 0 := by have := hi.1; simp at this; lia
    have hy : y = 0 := by have := hi.2.1; simp at this; lia
    subst hx; subst hy; simp [columnShape]
  | [n], [x, y], hi =>
    have hy : y = 0 := by have := hi.2.1; simp at this; lia
    subst hy
    exact ⟨⟨hi.1, trivial⟩, by simp [columnShape]⟩
  | m :: n :: s, i, hi =>
    have hi' : InBounds i (m :: n :: s) := hi
    have hl : i.length = s.length + 2 := by rw [hi'.length_eq]; simp
    simp only [List.length_cons, List.take_of_length_le (show i.length ≤ s.length + 1 + 1 by lia)]
    exact ⟨hi, rfl⟩

/-- The entry of `a` reshaped to `columnShape a.shape` at `i` is the entry of `a` at the first
`a.ndim` coordinates of `i`. -/
@[simp] theorem getElem_reshape_columnShape (a : NDArray α) (i : List Nat)
    (hi : InBounds i (a.reshape (columnShape a.shape) (by simp)).shape) :
    (a.reshape (columnShape a.shape) (by simp))[i] =
      a[i.take a.ndim]'(inBounds_take_columnShape (by simpa using hi)).1 :=
  getElem_reshape_of_flatIndex_eq _ _ _ _ _ _ (inBounds_take_columnShape (by simpa using hi)).2

/-! ### Concatenating transformed arrays -/

section ConcatMap

variable {R : NDArray α → NDArray α} {F : Shape → Shape} {G : Nat → List Nat → List Nat}

/-- The shapes of the arrays `R a`, for `R` with shapes `F`. -/
theorem shapes_map (hF : ∀ a, (R a).shape = F a.shape) (as : List (NDArray α)) :
    shapes (as.map R) = as.map fun a => F a.shape := by
  simp [hF]

/-- The array of the entry at `j` of a concatenation of the arrays `R a`. -/
theorem concat_map_locate_lt {as : List (NDArray α)} {k : Nat}
    (hc : ConcatCompat (as.map fun a => F a.shape) k) {j : List Nat}
    (hj : InBounds j (concatShape (as.map fun a => F a.shape) k)) :
    (locate (concatLengths (as.map fun a => F a.shape) k) (j.getD k 0)).1 < as.length := by
  simpa using hc.locate_fst_lt hj

/-- The multi-index of the entry at `j` of a concatenation of the arrays `R a` is valid in its
array. -/
theorem concat_map_inBounds
    (hGb : ∀ (a : NDArray α) i, InBounds i (F a.shape) → InBounds (G a.ndim i) a.shape)
    {as : List (NDArray α)} {k : Nat} (hc : ConcatCompat (as.map fun a => F a.shape) k)
    {j : List Nat} (hj : InBounds j (concatShape (as.map fun a => F a.shape) k)) :
    InBounds (G (as[(locate (concatLengths (as.map fun a => F a.shape) k) (j.getD k 0)).1]'(
        concat_map_locate_lt hc hj)).ndim
      (j.set k (locate (concatLengths (as.map fun a => F a.shape) k) (j.getD k 0)).2))
      (as[(locate (concatLengths (as.map fun a => F a.shape) k) (j.getD k 0)).1]'(
        concat_map_locate_lt hc hj)).shape := by
  apply hGb
  have := hc.inBounds hj
  simpa using this

/-- The entry at `j` of the concatenation along `k` of the arrays `R a`, where `R a` has the shape
`F a.shape` and its entry at `i` is the entry of `a` at `G a.ndim i`: with
`(c, x) = locate ns j[k]` for the lengths `ns` along `k`, the entry of the array number `c` at
`G (j.set k x)`. -/
theorem getElem_concat_map (hF : ∀ a, (R a).shape = F a.shape)
    (hGb : ∀ (a : NDArray α) i, InBounds i (F a.shape) → InBounds (G a.ndim i) a.shape)
    (hG : ∀ (a : NDArray α) i (hi : InBounds i (R a).shape),
      (R a)[i] = a[G a.ndim i]'(hGb a i (hF a ▸ hi)))
    {as : List (NDArray α)} {k : Nat} (hc : ConcatCompat (shapes (as.map R)) k) (j : List Nat)
    (hj : InBounds j (concat (as.map R) k hc).shape) :
    (concat (as.map R) k hc)[j] =
      (as[(locate (concatLengths (as.map fun a => F a.shape) k) (j.getD k 0)).1]'(
        concat_map_locate_lt (shapes_map hF as ▸ hc) (by simpa [shapes_map hF] using hj)))[
        G (as[(locate (concatLengths (as.map fun a => F a.shape) k) (j.getD k 0)).1]'(
          concat_map_locate_lt (shapes_map hF as ▸ hc) (by simpa [shapes_map hF] using hj))).ndim
          (j.set k (locate (concatLengths (as.map fun a => F a.shape) k) (j.getD k 0)).2)]'(
        concat_map_inBounds hGb (shapes_map hF as ▸ hc) (by simpa [shapes_map hF] using hj)) := by
  rw [getElem_concat]
  simp only [List.getElem_map, shapes_map hF]
  rw [hG]

/-- `concat?` of the arrays `R a` along an axis that is the axis `k` of the first one. -/
theorem concat?_map_eq {ax : Int} {k : Nat} {as : List (NDArray α)}
    (hk : ∀ a, as.head? = some a → normalizeAxis (R a).ndim ax = some k) :
    concat? (as.map R) (some ax) =
      if h : ConcatCompat (shapes (as.map R)) k then some (concat _ k h) else none := by
  cases as with
  | nil => simp [concat?, ConcatCompat]
  | cons a rest => exact concat?_cons_some (hk a rfl)

/-- `concat?` of the arrays `R a` along an axis that is the axis `k` of the first one succeeds
exactly when their shapes agree outside `k`. -/
theorem isSome_concat?_map (hF : ∀ a, (R a).shape = F a.shape) {ax : Int} {k : Nat}
    {as : List (NDArray α)} (hk : ∀ a, as.head? = some a → normalizeAxis (R a).ndim ax = some k) :
    (concat? (as.map R) (some ax)).isSome ↔ ConcatCompat (as.map fun a => F a.shape) k := by
  rw [concat?_map_eq hk, ← shapes_map hF]
  split
  · rename_i hc; exact ⟨fun _ => hc, fun _ => rfl⟩
  · rename_i hc; exact ⟨fun h => absurd h (by simp), fun h => absurd h hc⟩

/-- A successful `concat?` of the arrays `R a` along an axis that is the axis `k` of the first one
is their `concat` along `k`. -/
theorem eq_concat_of_concat?_map_eq_some {ax : Int} {k : Nat} {as : List (NDArray α)}
    (hk : ∀ a, as.head? = some a → normalizeAxis (R a).ndim ax = some k) {b : NDArray α}
    (h : concat? (as.map R) (some ax) = some b) :
    ∃ hc : ConcatCompat (shapes (as.map R)) k, b = concat (as.map R) k hc := by
  rw [concat?_map_eq hk] at h
  split at h
  · rename_i hc
    exact ⟨hc, (Option.some.inj h).symm⟩
  · cases h

end ConcatMap

/-! ### `vstack?` -/

/-- The source multi-index of `atLeast2d` is valid. -/
theorem inBounds_atLeast2d (a : NDArray α) (i : List Nat) (hi : InBounds i (atLeast2dShape a.shape)) :
    InBounds (i.drop (2 - a.ndim)) a.shape :=
  (inBounds_drop_atLeast2dShape hi).1

/-- `atLeast2dShape` has at least two axes. -/
theorem two_le_length_atLeast2dShape (s : Shape) : 2 ≤ (atLeast2dShape s).length := by
  match s with
  | [] => simp [atLeast2dShape]
  | [n] => simp [atLeast2dShape]
  | m :: n :: s => simp [atLeast2dShape]

/-- `0` is an axis of `atLeast2d a`. -/
theorem normalizeAxis_atLeast2d_zero (a : NDArray α) : normalizeAxis a.atLeast2d.ndim 0 = some 0 := by
  have := two_le_length_atLeast2dShape a.shape
  exact normalizeAxis_of_lt (n := a.atLeast2d.ndim) (k := 0) (by simp [ndim]; lia)

/-- `vstack?` succeeds exactly when there is an array and the arrays, made at least 2-dimensional,
agree outside their first axis. -/
theorem isSome_vstack? (as : List (NDArray α)) :
    (vstack? as).isSome ↔ ConcatCompat (as.map fun a => atLeast2dShape a.shape) 0 :=
  isSome_concat?_map shape_atLeast2d fun a _ => normalizeAxis_atLeast2d_zero a

/-- The shape of a successful `vstack?`: the arrays made at least 2-dimensional, concatenated along
the first axis. -/
theorem shape_of_vstack?_eq_some {as : List (NDArray α)} {b : NDArray α} (h : vstack? as = some b) :
    b.shape = concatShape (as.map fun a => atLeast2dShape a.shape) 0 := by
  obtain ⟨hc, rfl⟩ := eq_concat_of_concat?_map_eq_some (fun a _ => normalizeAxis_atLeast2d_zero a) h
  rw [shape_concat, shapes_map shape_atLeast2d]

/-- The shapes of a successful `vstack?` are compatible. -/
theorem concatCompat_of_vstack?_eq_some {as : List (NDArray α)} {b : NDArray α}
    (h : vstack? as = some b) : ConcatCompat (as.map fun a => atLeast2dShape a.shape) 0 :=
  (isSome_vstack? as).1 (by rw [h]; rfl)

/-- The entry at `j` of a successful `vstack?`: with `(c, x) = locate ns j[0]` for the lengths `ns`
of the first axes of the arrays made at least 2-dimensional, the entry of the array number `c` at
`j` with `j[0]` replaced by `x`, without the leading axes that `atleast_2d` adds. -/
theorem getElem_of_vstack?_eq_some {as : List (NDArray α)} {b : NDArray α} (h : vstack? as = some b)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = (as[(locate (concatLengths (as.map fun a => atLeast2dShape a.shape) 0) (j.getD 0 0)).1]'(
        concat_map_locate_lt (concatCompat_of_vstack?_eq_some h) (shape_of_vstack?_eq_some h ▸ hj)))[
      (j.set 0 (locate (concatLengths (as.map fun a => atLeast2dShape a.shape) 0) (j.getD 0 0)).2).drop
        (2 - (as[(locate (concatLengths (as.map fun a => atLeast2dShape a.shape) 0) (j.getD 0 0)).1]'(
          concat_map_locate_lt (concatCompat_of_vstack?_eq_some h)
            (shape_of_vstack?_eq_some h ▸ hj))).ndim)]'(
        concat_map_inBounds (G := fun n i => i.drop (2 - n)) inBounds_atLeast2d
          (concatCompat_of_vstack?_eq_some h) (shape_of_vstack?_eq_some h ▸ hj)) := by
  obtain ⟨hc, e⟩ := eq_concat_of_concat?_map_eq_some (fun a _ => normalizeAxis_atLeast2d_zero a) h
  rw [getElem_of_eq e]
  exact getElem_concat_map (G := fun n i => i.drop (2 - n)) shape_atLeast2d inBounds_atLeast2d
    getElem_atLeast2d hc j _

/-! ### `dstack?` -/

/-- The source multi-index of `atLeast3d` is valid. -/
theorem inBounds_atLeast3d (a : NDArray α) (i : List Nat) (hi : InBounds i (atLeast3dShape a.shape)) :
    InBounds (atLeast3dIndex a.ndim i) a.shape :=
  (inBounds_atLeast3dIndex hi).1

/-- `atLeast3dShape` has at least three axes. -/
theorem three_le_length_atLeast3dShape (s : Shape) : 3 ≤ (atLeast3dShape s).length := by
  match s with
  | [] => simp [atLeast3dShape]
  | [n] => simp [atLeast3dShape]
  | [m, n] => simp [atLeast3dShape]
  | m :: n :: p :: s => simp [atLeast3dShape]

/-- `2` is an axis of `atLeast3d a`. -/
theorem normalizeAxis_atLeast3d_two (a : NDArray α) : normalizeAxis a.atLeast3d.ndim 2 = some 2 := by
  have := three_le_length_atLeast3dShape a.shape
  exact normalizeAxis_of_lt (n := a.atLeast3d.ndim) (k := 2) (by simp [ndim]; lia)

/-- `dstack?` succeeds exactly when there is an array and the arrays, made at least 3-dimensional,
agree outside their third axis. -/
theorem isSome_dstack? (as : List (NDArray α)) :
    (dstack? as).isSome ↔ ConcatCompat (as.map fun a => atLeast3dShape a.shape) 2 :=
  isSome_concat?_map shape_atLeast3d fun a _ => normalizeAxis_atLeast3d_two a

/-- The shape of a successful `dstack?`: the arrays made at least 3-dimensional, concatenated along
the third axis. -/
theorem shape_of_dstack?_eq_some {as : List (NDArray α)} {b : NDArray α} (h : dstack? as = some b) :
    b.shape = concatShape (as.map fun a => atLeast3dShape a.shape) 2 := by
  obtain ⟨hc, rfl⟩ := eq_concat_of_concat?_map_eq_some (fun a _ => normalizeAxis_atLeast3d_two a) h
  rw [shape_concat, shapes_map shape_atLeast3d]

/-- The shapes of a successful `dstack?` are compatible. -/
theorem concatCompat_of_dstack?_eq_some {as : List (NDArray α)} {b : NDArray α}
    (h : dstack? as = some b) : ConcatCompat (as.map fun a => atLeast3dShape a.shape) 2 :=
  (isSome_dstack? as).1 (by rw [h]; rfl)

/-- The entry at `j` of a successful `dstack?`: with `(c, x) = locate ns j[2]` for the lengths `ns`
of the third axes of the arrays made at least 3-dimensional, the entry of the array number `c` at
`j` with `j[2]` replaced by `x`, without the axes that `atleast_3d` adds (`atLeast3dIndex`). -/
theorem getElem_of_dstack?_eq_some {as : List (NDArray α)} {b : NDArray α} (h : dstack? as = some b)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = (as[(locate (concatLengths (as.map fun a => atLeast3dShape a.shape) 2) (j.getD 2 0)).1]'(
        concat_map_locate_lt (concatCompat_of_dstack?_eq_some h) (shape_of_dstack?_eq_some h ▸ hj)))[
      atLeast3dIndex
        (as[(locate (concatLengths (as.map fun a => atLeast3dShape a.shape) 2) (j.getD 2 0)).1]'(
          concat_map_locate_lt (concatCompat_of_dstack?_eq_some h)
            (shape_of_dstack?_eq_some h ▸ hj))).ndim
        (j.set 2 (locate (concatLengths (as.map fun a => atLeast3dShape a.shape) 2) (j.getD 2 0)).2)]'(
        concat_map_inBounds (G := atLeast3dIndex) inBounds_atLeast3d
          (concatCompat_of_dstack?_eq_some h) (shape_of_dstack?_eq_some h ▸ hj)) := by
  obtain ⟨hc, e⟩ := eq_concat_of_concat?_map_eq_some (fun a _ => normalizeAxis_atLeast3d_two a) h
  rw [getElem_of_eq e]
  exact getElem_concat_map (G := atLeast3dIndex) shape_atLeast3d inBounds_atLeast3d
    getElem_atLeast3d hc j _

/-! ### `columnStack?` -/

/-- The source multi-index of the reshape to `columnShape` is valid. -/
theorem inBounds_columnShape (a : NDArray α) (i : List Nat) (hi : InBounds i (columnShape a.shape)) :
    InBounds (i.take a.ndim) a.shape :=
  (inBounds_take_columnShape hi).1

/-- `columnShape` has at least two axes. -/
theorem two_le_length_columnShape (s : Shape) : 2 ≤ (columnShape s).length := by
  match s with
  | [] => simp [columnShape]
  | [n] => simp [columnShape]
  | m :: n :: s => simp [columnShape]

/-- `1` is an axis of `a` reshaped to `columnShape a.shape`. -/
theorem normalizeAxis_columnShape_one (a : NDArray α) :
    normalizeAxis (a.reshape (columnShape a.shape) (by simp)).ndim 1 = some 1 := by
  have := two_le_length_columnShape a.shape
  exact normalizeAxis_of_lt (k := 1) (by simp [ndim]; lia)

/-- The shape of `a` reshaped to `columnShape a.shape`. -/
theorem shape_reshape_columnShape (a : NDArray α) :
    (a.reshape (columnShape a.shape) (by simp)).shape = columnShape a.shape := by
  rfl

/-- `columnStack?` succeeds exactly when there is an array and the arrays, with the 0- and
1-dimensional ones made columns, agree outside their second axis. -/
theorem isSome_columnStack? (as : List (NDArray α)) :
    (columnStack? as).isSome ↔ ConcatCompat (as.map fun a => columnShape a.shape) 1 :=
  isSome_concat?_map shape_reshape_columnShape fun a _ => normalizeAxis_columnShape_one a

/-- The shape of a successful `columnStack?`: the arrays, with the 0- and 1-dimensional ones made
columns, concatenated along the second axis. -/
theorem shape_of_columnStack?_eq_some {as : List (NDArray α)} {b : NDArray α}
    (h : columnStack? as = some b) :
    b.shape = concatShape (as.map fun a => columnShape a.shape) 1 := by
  obtain ⟨hc, rfl⟩ := eq_concat_of_concat?_map_eq_some
    (fun a _ => normalizeAxis_columnShape_one a) h
  rw [shape_concat, shapes_map shape_reshape_columnShape]

/-- The shapes of a successful `columnStack?` are compatible. -/
theorem concatCompat_of_columnStack?_eq_some {as : List (NDArray α)} {b : NDArray α}
    (h : columnStack? as = some b) : ConcatCompat (as.map fun a => columnShape a.shape) 1 :=
  (isSome_columnStack? as).1 (by rw [h]; rfl)

/-- The entry at `j` of a successful `columnStack?`: with `(c, x) = locate ns j[1]` for the lengths
`ns` of the second axes of the arrays made columns, the entry of the array number `c` at `j` with
`j[1]` replaced by `x`, restricted to the axes of that array. -/
theorem getElem_of_columnStack?_eq_some {as : List (NDArray α)} {b : NDArray α}
    (h : columnStack? as = some b) (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = (as[(locate (concatLengths (as.map fun a => columnShape a.shape) 1) (j.getD 1 0)).1]'(
        concat_map_locate_lt (concatCompat_of_columnStack?_eq_some h)
          (shape_of_columnStack?_eq_some h ▸ hj)))[
      (j.set 1 (locate (concatLengths (as.map fun a => columnShape a.shape) 1) (j.getD 1 0)).2).take
        (as[(locate (concatLengths (as.map fun a => columnShape a.shape) 1) (j.getD 1 0)).1]'(
          concat_map_locate_lt (concatCompat_of_columnStack?_eq_some h)
            (shape_of_columnStack?_eq_some h ▸ hj))).ndim]'(
        concat_map_inBounds (G := fun n i => i.take n) inBounds_columnShape
          (concatCompat_of_columnStack?_eq_some h) (shape_of_columnStack?_eq_some h ▸ hj)) := by
  obtain ⟨hc, e⟩ := eq_concat_of_concat?_map_eq_some
    (fun a _ => normalizeAxis_columnShape_one a) h
  rw [getElem_of_eq e]
  exact getElem_concat_map (G := fun n i => i.take n) shape_reshape_columnShape
    inBounds_columnShape getElem_reshape_columnShape hc j _

/-! ### `hstack?` -/

/-- The axis along which `hstack` concatenates arrays whose first one has `n` axes: the first one
if `n ≤ 1`, the second one otherwise. -/
@[expose] def hstackAxis (n : Nat) : Nat := if n ≤ 1 then 0 else 1

/-- The source multi-index of `atLeast1d` is valid. -/
theorem inBounds_atLeast1d (a : NDArray α) (i : List Nat) (hi : InBounds i (atLeast1dShape a.shape)) :
    InBounds (i.drop (1 - a.ndim)) a.shape :=
  (inBounds_drop_atLeast1dShape hi).1

/-- `hstackAxis` is an axis of the array made at least 1-dimensional. -/
theorem hstackAxis_lt_length_atLeast1dShape (s : Shape) :
    hstackAxis s.length < (atLeast1dShape s).length := by
  match s with
  | [] => simp [atLeast1dShape, hstackAxis]
  | [n] => simp [atLeast1dShape, hstackAxis]
  | m :: n :: s => simp [atLeast1dShape, hstackAxis]

/-- The axis that `hstack?` computes from the first array made at least 1-dimensional is
`hstackAxis`. -/
theorem hstackAxis_eq_ite (s : Shape) :
    (if (atLeast1dShape s).length = 1 then 0 else 1 : Int) = ((hstackAxis s.length : Nat) : Int) := by
  match s with
  | [] => simp [atLeast1dShape, hstackAxis]
  | [n] => simp [atLeast1dShape, hstackAxis]
  | m :: n :: s => simp [atLeast1dShape, hstackAxis]

/-- `hstack?` is the concatenation of the arrays made at least 1-dimensional along `hstackAxis`. -/
theorem hstack?_eq (as : List (NDArray α)) :
    hstack? as = concat? (as.map atLeast1d) (some (hstackAxis (as.headD default).ndim)) := by
  cases as with
  | nil => rfl
  | cons a rest =>
    rw [hstack?_cons]
    congr 2
    simp only [List.headD_cons, ndim, shape_atLeast1d]
    exact hstackAxis_eq_ite a.shape

/-- `hstackAxis` is an axis of the first array made at least 1-dimensional. -/
theorem normalizeAxis_atLeast1d_hstackAxis {as : List (NDArray α)} (a : NDArray α)
    (ha : as.head? = some a) :
    normalizeAxis a.atLeast1d.ndim (hstackAxis (as.headD default).ndim) =
      some (hstackAxis (as.headD default).ndim) := by
  cases as with
  | nil => cases ha
  | cons b rest =>
    cases ha
    apply normalizeAxis_of_lt
    simp only [ndim, shape_atLeast1d, List.headD_cons]
    exact hstackAxis_lt_length_atLeast1dShape a.shape

/-- `hstack?` succeeds exactly when there is an array and the arrays, made at least 1-dimensional,
agree outside the axis `hstackAxis` (the first axis if the first array has at most one axis, the
second one otherwise). -/
theorem isSome_hstack? (as : List (NDArray α)) :
    (hstack? as).isSome ↔
      ConcatCompat (as.map fun a => atLeast1dShape a.shape) (hstackAxis (as.headD default).ndim) := by
  rw [hstack?_eq]
  exact isSome_concat?_map shape_atLeast1d normalizeAxis_atLeast1d_hstackAxis

/-- The shape of a successful `hstack?`: the arrays made at least 1-dimensional, concatenated along
`hstackAxis`. -/
theorem shape_of_hstack?_eq_some {as : List (NDArray α)} {b : NDArray α} (h : hstack? as = some b) :
    b.shape = concatShape (as.map fun a => atLeast1dShape a.shape) (hstackAxis (as.headD default).ndim) := by
  rw [hstack?_eq] at h
  obtain ⟨hc, rfl⟩ := eq_concat_of_concat?_map_eq_some normalizeAxis_atLeast1d_hstackAxis h
  rw [shape_concat, shapes_map shape_atLeast1d]

/-- The shapes of a successful `hstack?` are compatible. -/
theorem concatCompat_of_hstack?_eq_some {as : List (NDArray α)} {b : NDArray α}
    (h : hstack? as = some b) :
    ConcatCompat (as.map fun a => atLeast1dShape a.shape) (hstackAxis (as.headD default).ndim) :=
  (isSome_hstack? as).1 (by rw [h]; rfl)

/-- The entry at `j` of a successful `hstack?`: with `k = hstackAxis` and `(c, x) = locate ns j[k]`
for the lengths `ns` along `k` of the arrays made at least 1-dimensional, the entry of the array
number `c` at `j` with `j[k]` replaced by `x`, without the axis that `atLeast1d` adds to a
0-dimensional array. -/
theorem getElem_of_hstack?_eq_some {as : List (NDArray α)} {b : NDArray α} (h : hstack? as = some b)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = (as[(locate (concatLengths (as.map fun a => atLeast1dShape a.shape)
          (hstackAxis (as.headD default).ndim)) (j.getD (hstackAxis (as.headD default).ndim) 0)).1]'(
        concat_map_locate_lt (concatCompat_of_hstack?_eq_some h) (shape_of_hstack?_eq_some h ▸ hj)))[
      (j.set (hstackAxis (as.headD default).ndim) (locate (concatLengths
          (as.map fun a => atLeast1dShape a.shape) (hstackAxis (as.headD default).ndim))
          (j.getD (hstackAxis (as.headD default).ndim) 0)).2).drop
        (1 - (as[(locate (concatLengths (as.map fun a => atLeast1dShape a.shape)
          (hstackAxis (as.headD default).ndim)) (j.getD (hstackAxis (as.headD default).ndim) 0)).1]'(
          concat_map_locate_lt (concatCompat_of_hstack?_eq_some h)
            (shape_of_hstack?_eq_some h ▸ hj))).ndim)]'(
        concat_map_inBounds (G := fun n i => i.drop (1 - n)) inBounds_atLeast1d
          (concatCompat_of_hstack?_eq_some h) (shape_of_hstack?_eq_some h ▸ hj)) := by
  have h' := h
  rw [hstack?_eq] at h'
  obtain ⟨hc, e⟩ := eq_concat_of_concat?_map_eq_some normalizeAxis_atLeast1d_hstackAxis h'
  rw [getElem_of_eq e]
  exact getElem_concat_map (G := fun n i => i.drop (1 - n)) shape_atLeast1d inBounds_atLeast1d
    getElem_atLeast1d hc j _

end NDArray

end Numeric
