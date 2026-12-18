/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.AdvancedIndex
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
# Splitting arrays

NumPy's `split`, `array_split`, `hsplit`, `vsplit` and `dsplit`: the pieces of an array between
division points along an axis.

* `sliceAxis a k start len` is the piece of the entries `start, …, start + len - 1` along the axis
  `k`: a `take` of these indices (`getElem_sliceAxis`).
* The division points are either given, as integers clamped one by one as the bounds of Python's
  slices (`clampBound`), or `sectionPoints n s`, NumPy's division of `n` entries into `s` pieces whose
  lengths differ by at most one, the longer ones first.
* `arraySplit?` accepts any number of sections, `split?` only one that divides the length, as in
  NumPy; `hsplit?`, `vsplit?` and `dsplit?` split along the axis NumPy chooses.
-/

public section

universe u

namespace Numeric

/-- Python's clamping of a slice bound `p` to `[0, n]`, after adding `n` to a negative `p`. -/
@[expose] def clampBound (n : Nat) (p : Int) : Nat :=
  if p < 0 then (p + n).toNat else min p.toNat n

theorem clampBound_le (n : Nat) (p : Int) : clampBound n p ≤ n := by
  unfold clampBound
  split <;> lia

/-- NumPy's division points of `n` entries into `s` pieces (`array_split` with a number of
sections): the first `n % s` pieces have `n / s + 1` entries and the others `n / s`. -/
@[expose] def sectionPoints (n s : Nat) : List Nat :=
  (List.range (s + 1)).map fun i => i * (n / s) + min i (n % s)

theorem sectionPoints_le {n s : Nat} : ∀ p ∈ sectionPoints n s, p ≤ n := by
  intro p hp
  simp only [sectionPoints, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hd := Nat.div_add_mod n s
  have hle : i * (n / s) ≤ s * (n / s) := Nat.mul_le_mul_right _ (by lia)
  generalize n / s = q at *
  generalize s * q = sq at *
  have : min i (n % s) ≤ n % s := Nat.min_le_right _ _
  lia

/-- The pieces of the integers `points` of a split, as clamped division points. -/
@[expose] def splitBounds (n : Nat) (points : List Int) : List Nat :=
  0 :: points.map (clampBound n) ++ [n]

theorem splitBounds_le {n : Nat} {points : List Int} : ∀ p ∈ splitBounds n points, p ≤ n := by
  intro p hp
  rw [splitBounds, List.mem_append, List.mem_cons, List.mem_map, List.mem_singleton] at hp
  rcases hp with (rfl | ⟨x, -, rfl⟩) | rfl
  · exact Nat.zero_le _
  · exact clampBound_le _ _
  · exact Nat.le_refl _

/-- How to split: into a number of sections, or at division points. -/
inductive Sections where
  | count (s : Nat)
  | points (ps : List Int)

namespace NDArray

variable {α : Type u} [Storage α]

/-- The integers `start, …, start + len - 1`, as an array. -/
@[expose] def rangeIndices (start len : Nat) : NDArray Int :=
  ofArray [len] (Array.ofFn fun i : Fin len => ((start + i : Nat) : Int)) (by simp)

theorem rangeIndices_valid {start len n : Nat} (h : start + len ≤ n) :
    IndicesIn (rangeIndices start len) n := by
  intro x hx
  simp only [rangeIndices, toList, toArray_ofArray, Array.toList_ofFn, List.mem_ofFn] at hx
  obtain ⟨⟨i, hi⟩, rfl⟩ := hx
  constructor <;> lia

/-- The entries `start, …, start + len - 1` of `a` along the axis `k`, with the other axes whole: a
`take` of these indices. -/
@[expose] def sliceAxis (a : NDArray α) (k : Nat) (hk : k < a.ndim) (start len : Nat)
    (h : start + len ≤ a.shape.getD k 0) : NDArray α :=
  a.take (rangeIndices start len) k hk (rangeIndices_valid h)

/-- The pieces of `a` along the axis `k` between consecutive division points `ps`. -/
@[expose] def piecesBetween (a : NDArray α) (k : Nat) (hk : k < a.ndim) :
    (ps : List Nat) → (∀ p ∈ ps, p ≤ a.shape.getD k 0) → List (NDArray α)
  | p :: q :: rest, h =>
    a.sliceAxis k hk p (q - p) (by
      have := h p List.mem_cons_self
      have := h q (List.mem_cons_of_mem _ List.mem_cons_self)
      lia) ::
      piecesBetween a k hk (q :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
  | _, _ => []

/-- NumPy's `array_split(a, sections, axis)`: `s` pieces whose lengths differ by at most one, the
longer ones first, for `.count s` (`s > 0`), or the pieces between the clamped division points
`0, ps…, n` for `.points ps`. `none` where NumPy raises: an invalid axis, or `.count 0`. -/
@[expose] def arraySplit? (a : NDArray α) (sections : Sections) (axis : Int := 0) :
    Option (List (NDArray α)) :=
  match h : normalizeAxis a.ndim axis with
  | none => none
  | some k =>
    have hk : k < a.ndim := normalizeAxis_lt h
    match sections with
    | .count s =>
      if s = 0 then none
      else some (a.piecesBetween k hk (sectionPoints (a.shape.getD k 0) s) sectionPoints_le)
    | .points ps => some (a.piecesBetween k hk (splitBounds (a.shape.getD k 0) ps) splitBounds_le)

/-- NumPy's `array_split`. Panics where NumPy raises. -/
def arraySplit! (a : NDArray α) (sections : Sections) (axis : Int := 0) : List (NDArray α) :=
  getOrPanic (a.arraySplit? sections axis) "array_split: invalid axis or number of sections"

/-- NumPy's `split(a, sections, axis)`: `array_split`, except that a number of sections must divide
the length of the axis. -/
@[expose] def split? (a : NDArray α) (sections : Sections) (axis : Int := 0) :
    Option (List (NDArray α)) :=
  match sections, normalizeAxis a.ndim axis with
  | .count s, some k =>
    if 0 < s ∧ a.shape.getD k 0 % s = 0 then a.arraySplit? sections axis else none
  | .count _, none => none
  | .points _, _ => a.arraySplit? sections axis

/-- NumPy's `split`. Panics where NumPy raises. -/
def split! (a : NDArray α) (sections : Sections) (axis : Int := 0) : List (NDArray α) :=
  getOrPanic (a.split? sections axis) "split: array split does not result in an equal division"

/-- NumPy's `hsplit`: `split` along the second axis, or along the first for 1-dimensional arrays;
`none` for 0-dimensional ones. -/
@[expose] def hsplit? (a : NDArray α) (sections : Sections) : Option (List (NDArray α)) :=
  if a.ndim = 0 then none else a.split? sections (if a.ndim > 1 then 1 else 0)

/-- NumPy's `vsplit`: `split` along the first axis, for arrays with at least two axes. -/
@[expose] def vsplit? (a : NDArray α) (sections : Sections) : Option (List (NDArray α)) :=
  if a.ndim < 2 then none else a.split? sections 0

/-- NumPy's `dsplit`: `split` along the third axis, for arrays with at least three axes. -/
@[expose] def dsplit? (a : NDArray α) (sections : Sections) : Option (List (NDArray α)) :=
  if a.ndim < 3 then none else a.split? sections 2

end NDArray

end Numeric
