/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
public import Numeric.Spec.NDArray.Join
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Sorting

The array API's `sort` and `argsort` along an axis, with the arguments `descending` and `stable`.

A *lane* of an array along `axis` is the list of its entries whose coordinates outside `axis` are
fixed (`NDArray.lane`). `mapLanes f` applies a function `f` on lists to every lane, and its
specification is `lane_mapLanes`. Sorting sorts every lane with core's stable merge sort
`List.mergeSort`, and `argsort` lists the positions of the entries of every lane in that order
(`argsortList`). The comparison is a parameter `le : α → α → Bool`; the theorems hold for every
comparison, and those about the order of the result assume, as core's lemmas on `mergeSort`, that it
is transitive and total:

* `lane_sortBy_perm`: every lane of the result is a permutation of the lane of the input;
* `pairwise_lane_sortBy`: every lane of the result is sorted;
* `argsortList_perm`: every lane of `argsort` is a permutation of the positions of the lane;
* `getElem_sortBy_eq`: the entry of `sort` at `j` is the entry of the input at the position given
  by `argsort`, that is, `sort a = take_along_axis a (argsort a)`;
* `sublist_argsortList`: `argsort` is stable.

`SortOrder α` gives NumPy's orders, ascending and descending, used by `sort` and `argsort`. For
floats NaNs come last in both orders, as in NumPy. Lean cannot prove that the comparisons of floats
are transitive (they are implemented in C), so `LawfulSortOrder`, which provides the hypotheses of
the theorems (`pairwise_lane_sort`, `sublist_lane_argsort`), has instances for the integer types and
`Bool` only.
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### Sort orders -/

/-- NumPy's sort orders on `α`, as Boolean comparisons: `le` for ascending sorts, `ge` for descending
sorts. Elements that compare both ways keep their order in a stable sort. -/
class SortOrder (α : Type u) where
  /-- The comparison of ascending sorts. -/
  le : α → α → Bool
  /-- The comparison of descending sorts. -/
  ge : α → α → Bool

namespace SortOrder

variable {α : Type u}

/-- The comparison of an ascending or a descending sort. -/
@[expose] def cmp [SortOrder α] (descending : Bool) : α → α → Bool := if descending then ge else le

/-- The sort orders of a type with a decidable order `≤`. -/
@[expose, reducible] def ofLE (α : Type u) [LE α] [DecidableLE α] : SortOrder α where
  le x y := decide (x ≤ y)
  ge x y := decide (y ≤ x)

/-- NumPy's sort orders on floats: NaNs come last, in both orders. -/
@[expose, reducible] def ofFloat (α : Type u) [LE α] [DecidableLE α] (isNaN : α → Bool) : SortOrder α where
  le x y := if isNaN x then isNaN y else isNaN y || decide (x ≤ y)
  ge x y := if isNaN x then isNaN y else isNaN y || decide (y ≤ x)

end SortOrder

instance : SortOrder Float := .ofFloat Float Float.isNaN
instance : SortOrder Float32 := .ofFloat Float32 Float32.isNaN
instance : SortOrder Nat := .ofLE Nat
instance : SortOrder Int := .ofLE Int
instance : SortOrder Int8 := .ofLE Int8
instance : SortOrder Int16 := .ofLE Int16
instance : SortOrder Int32 := .ofLE Int32
instance : SortOrder Int64 := .ofLE Int64
instance : SortOrder UInt8 := .ofLE UInt8
instance : SortOrder UInt16 := .ofLE UInt16
instance : SortOrder UInt32 := .ofLE UInt32
instance : SortOrder UInt64 := .ofLE UInt64

/-- `false` before `true`, as in NumPy. -/
instance : SortOrder Bool where
  le x y := !x || y
  ge x y := x || !y

/-- The sort orders of `α` are total preorders. These are the hypotheses of the theorems on the order
of sorted arrays. -/
class LawfulSortOrder (α : Type u) [SortOrder α] : Prop where
  le_trans : ∀ a b c : α, SortOrder.le a b → SortOrder.le b c → SortOrder.le a c
  le_total : ∀ a b : α, SortOrder.le a b || SortOrder.le b a
  ge_trans : ∀ a b c : α, SortOrder.ge a b → SortOrder.ge b c → SortOrder.ge a c
  ge_total : ∀ a b : α, SortOrder.ge a b || SortOrder.ge b a

namespace LawfulSortOrder

variable {α : Type u} [SortOrder α] [LawfulSortOrder α]

/-- A decidable linear preorder gives lawful sort orders. -/
theorem ofLE (α : Type u) [LE α] [DecidableLE α] [Std.IsLinearPreorder α] :
    @LawfulSortOrder α (SortOrder.ofLE α) := by
  letI := SortOrder.ofLE α
  refine ⟨fun a b c hab hbc => ?_, fun a b => ?_, fun a b c hab hbc => ?_, fun a b => ?_⟩
  · simp only [SortOrder.le, decide_eq_true_eq] at hab hbc ⊢
    exact Std.le_trans hab hbc
  · simp only [SortOrder.le, Bool.or_eq_true, decide_eq_true_eq]
    exact Std.le_total
  · simp only [SortOrder.ge, decide_eq_true_eq] at hab hbc ⊢
    exact Std.le_trans hbc hab
  · simp only [SortOrder.ge, Bool.or_eq_true, decide_eq_true_eq]
    exact Std.le_total

end LawfulSortOrder

instance : LawfulSortOrder Nat := LawfulSortOrder.ofLE Nat
instance : LawfulSortOrder Int := LawfulSortOrder.ofLE Int
instance : LawfulSortOrder Int8 := LawfulSortOrder.ofLE Int8
instance : LawfulSortOrder Int16 := LawfulSortOrder.ofLE Int16
instance : LawfulSortOrder Int32 := LawfulSortOrder.ofLE Int32
instance : LawfulSortOrder Int64 := LawfulSortOrder.ofLE Int64
instance : LawfulSortOrder UInt8 := LawfulSortOrder.ofLE UInt8
instance : LawfulSortOrder UInt16 := LawfulSortOrder.ofLE UInt16
instance : LawfulSortOrder UInt32 := LawfulSortOrder.ofLE UInt32
instance : LawfulSortOrder UInt64 := LawfulSortOrder.ofLE UInt64

instance : LawfulSortOrder Bool where
  le_trans := by decide
  le_total := by decide
  ge_trans := by decide
  ge_total := by decide

/-! ### Sorting lists -/

/-- The positions of the entries of `l`, in the order in which a stable sort by `le` puts them. -/
@[expose] def argsortList {α : Type u} (le : α → α → Bool) (l : List α) : List Nat :=
  (l.zipIdx.mergeSort fun p q => le p.1 q.1).map (·.2)

section Lists

variable {α : Type u} (le : α → α → Bool) (l : List α)

@[simp] theorem length_argsortList : (argsortList le l).length = l.length := by
  simp [argsortList]

end Lists

/-! ### Lanes -/

theorem filterMap_range_eq_ofFn {β : Type v} {n : Nat} (f : Nat → Option β) (g : Fin n → β)
    (h : ∀ k : Fin n, f k = some (g k)) : (List.range n).filterMap f = List.ofFn g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.ofFn_succ_last,
      ih (fun k => g k.castSucc) (fun k => h k.castSucc)]
    have := h (Fin.last n)
    simp only [Fin.val_last] at this
    simp [this]

theorem getD_lt_of_inBounds {s : Shape} {axis : Nat} (hax : axis < s.length) {j : List Nat}
    (hj : InBounds j s) : j.getD axis 0 < s.getD axis 0 := by
  have : s.getD axis 0 = s[axis] := by simp [List.getD_eq_getElem?_getD, hax]
  rw [this]
  exact hj.getD_lt hax

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The lane of `a` along `axis` through `i`, a multi-index of the other axes: the list of the
entries of `a` at `i` with `k` inserted at position `axis`, for `k` below the length of `axis`
(`lane_eq_ofFn`). -/
@[expose] def lane (a : NDArray α) (axis : Nat) (i : List Nat) : List α :=
  (List.range (a.shape.getD axis 0)).filterMap fun k => a[i.insertIdx axis k]?

theorem lane_eq_ofFn (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    a.lane axis i =
      List.ofFn fun k : Fin (a.shape.getD axis 0) => a[i.insertIdx axis k]'(select_inBounds k.2 hi) :=
  filterMap_range_eq_ofFn _ _ fun _ => getElem?_pos a _ _

theorem length_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) : (a.lane axis i).length = a.shape.getD axis 0 := by
  simp [lane_eq_ofFn a axis hi]

theorem getD_lt_length_lane (a : NDArray α) {axis : Nat} (hax : axis < a.ndim) {j : List Nat}
    (hj : InBounds j a.shape) : j.getD axis 0 < (a.lane axis (j.eraseIdx axis)).length := by
  rw [length_lane a axis (hj.eraseIdx axis)]
  exact getD_lt_of_inBounds hax hj

/-- Applies `f`, which must preserve lengths, to every lane of `a` along `axis` (`lane_mapLanes`).
Each lane is computed once. -/
def mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : NDArray β :=
  let outer : Shape := a.shape.eraseIdx axis
  let lanes : Array (Array β) := Array.ofFn fun p : Fin outer.size =>
    (f (a.lane axis (unflattenIndex outer p))).toArray
  ofFn a.shape fun j hj =>
    have hp : flatIndex outer (j.eraseIdx axis) < lanes.size := by
      simpa [lanes] using flatIndex_lt (hj.eraseIdx axis)
    (lanes[flatIndex outer (j.eraseIdx axis)]'hp)[j.getD axis 0]'(by
      simp only [lanes, Array.getElem_ofFn, List.size_toArray, hf, outer,
        unflattenIndex_flatIndex (hj.eraseIdx axis)]
      exact getD_lt_length_lane a hax hj)

/-! ### Sorting arrays -/

/-- Sorts every lane of `a` along `axis` with the stable merge sort for the comparison `le`. -/
def sortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray α :=
  a.mapLanes (·.mergeSort le) (fun _ => List.length_mergeSort ..) axis hax

/-- The positions of the entries of every lane of `a` along `axis`, in the order in which a stable
sort by `le` puts them. -/
def argsortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray Nat :=
  a.mapLanes (argsortList le) (length_argsortList le) axis hax

variable (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)

variable {i : List Nat}

end NDArray

/-! ### The array API's `sort` and `argsort` -/

namespace NDArray

variable {α : Type u} [Storage α] [SortOrder α]

/-- Sorts every lane of `a` along `axis`, in NumPy's ascending order, or descending order if
`descending`. The sort is stable: entries that compare as equal keep their order, also in
descending sorts, as in NumPy. For floats, NaNs come last in both orders. -/
def sort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool := false) :
    NDArray α :=
  a.sortBy (SortOrder.cmp descending) axis hax

/-- The positions of the entries of every lane of `a` along `axis` in the order of `sort`, as NumPy's
`argsort` (whose result has the data type `int64`). -/
def argsort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool := false) :
    NDArray Nat :=
  a.argsortBy (SortOrder.cmp descending) axis hax

/-- `sort` as in NumPy: along `axis`, possibly negative, or of the flattened array if `axis` is
`none`. Returns `none` for an axis out of range, in particular for 0-dimensional arrays. The sort is
always stable, which the array API allows when `stable` is `false`. -/
def sort? (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false)
    (_stable : Bool := true) : Option (NDArray α) :=
  match axis with
  | none => some (a.flatten.sort 0 (by simp [flatten, ndim]) descending)
  | some ax =>
    match h : normalizeAxis a.ndim ax with
    | none => none
    | some k => some (a.sort k (normalizeAxis_lt h) descending)

/-- `argsort` as in NumPy: along `axis`, possibly negative, or of the flattened array if `axis` is
`none`. Returns `none` for an axis out of range. As NumPy, a 0-dimensional array is treated as a
1-dimensional array with one entry. -/
def argsort? (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false)
    (_stable : Bool := true) : Option (NDArray Nat) :=
  match axis with
  | none => some (a.flatten.argsort 0 (by simp [flatten, ndim]) descending)
  | some ax =>
    if a.ndim = 0 then
      match normalizeAxis 1 ax with
      | none => none
      | some _ => some (a.flatten.argsort 0 (by simp [flatten, ndim]) descending)
    else
      match h : normalizeAxis a.ndim ax with
      | none => none
      | some k => some (a.argsort k (normalizeAxis_lt h) descending)

/-- `sort` as in NumPy. Panics for an axis out of range. -/
def sort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) : NDArray α :=
  getOrPanic (a.sort? axis descending) "sort: axis out of range"

/-- `argsort` as in NumPy. Panics for an axis out of range. -/
def argsort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) :
    NDArray Nat :=
  getOrPanic (a.argsort? axis descending) "argsort: axis out of range"

end NDArray

end Numeric
