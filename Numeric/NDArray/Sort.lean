/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.Storage.Sort
public import Numeric.Properties.Storage.Sort
public import Numeric.NDArray.Join
public import Numeric.Properties.NDArray.Join
public import Numeric.Properties.FloatOrder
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
(`argsortList`) (`lane_sortBy`, `lane_argsortBy`). The comparison is a parameter
`le : α → α → Bool`; the theorems hold for every comparison, and those about the order of the result
assume, as core's lemmas on `mergeSort`, that it is transitive and total:

* `lane_sortBy_perm`: every lane of the result is a permutation of the lane of the input;
* `pairwise_lane_sortBy`: every lane of the result is sorted;
* `argsortList_perm`: every lane of `argsort` is a permutation of the positions of the lane;
* `getElem_sortBy_eq`: the entry of `sort` at `j` is the entry of the input at the position given
  by `argsort`, that is, `sort a = take_along_axis a (argsort a)`;
* `sublist_argsortList`: `argsort` is stable.

`SortOrder α` gives NumPy's orders, ascending and descending, used by `sort` and `argsort`. For
floats NaNs come last in both orders, as in NumPy. `LawfulSortOrder α` says that these orders are
total preorders: it provides the hypotheses of the theorems on the order of the results
(`pairwise_lane_sort`, `sublist_lane_argsort`). Its instances are the integer types, `Bool`, and the
floats `Float` and `Float32` (`LawfulSortOrder.ofFloat`): core defines the comparisons of floats
through a logical model, from which `Numeric.Properties.FloatOrder` proves that `≤` is transitive, and
total on the numbers that are not NaN; with NaNs last, the orders are then total preorders. So
sorting an array of floats sorts each lane, NaNs last, and `argsort` is stable.

The code does not build lists: `Storage.sortLanes` gathers the lanes one after the other in a
work buffer, runs on each of them the merge sort of `List.mergeSort` (the same splits and merges,
in place, with scratch space after the lanes: `Storage.sortSeg`), and scatters them back. Since
it makes the same comparisons as `List.mergeSort`, it gives the same result for every comparison,
transitive or not (`Storage.laneA_sortLanes`); `Storage.argsortLanes` sorts the positions of each
lane in the same way (`Storage.laneA_argsortLanes`).

`mapLanes`, `sortBy` and `argsortBy` are specifications, which the kernel evaluates: each entry is
read from the lane through it, sorted with `List.mergeSortFuel` (`argsortListFuel` for `argsortBy`).
Their code is in the twins `mapLanesImpl`, `sortByImpl` and `argsortByImpl`. `sort`, `argsort`,
`sort?` and `argsort?` are compositions of them, exposed so that the kernel evaluates them too. -/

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

namespace LawfulSortOrder

/-- NumPy's sort orders on floats (`SortOrder.ofFloat`: NaNs last) are total preorders when `≤` is
transitive, and total on the numbers that are not NaN. -/
theorem ofFloat (α : Type u) [LE α] [DecidableLE α] (isNaN : α → Bool)
    (le_trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (le_total : ∀ {x y : α}, isNaN x = false → isNaN y = false → x ≤ y ∨ y ≤ x) :
    @LawfulSortOrder α (SortOrder.ofFloat α isNaN) := by
  letI := SortOrder.ofFloat α isNaN
  refine ⟨fun a b c hab hbc => ?_, fun a b => ?_, fun a b c hab hbc => ?_, fun a b => ?_⟩
  · simp only [SortOrder.le] at hab hbc ⊢
    cases ha : isNaN a <;> cases hb : isNaN b <;> cases hc : isNaN c <;>
      simp_all only [↓reduceIte, Bool.false_or, decide_eq_true_eq, Bool.true_or, Bool.false_eq_true]
    exact le_trans hab hbc
  · simp only [SortOrder.le]
    cases ha : isNaN a <;> cases hb : isNaN b <;> simp
    exact le_total ha hb
  · simp only [SortOrder.ge] at hab hbc ⊢
    cases ha : isNaN a <;> cases hb : isNaN b <;> cases hc : isNaN c <;>
      simp_all only [↓reduceIte, Bool.false_or, decide_eq_true_eq, Bool.true_or, Bool.false_eq_true]
    exact le_trans hbc hab
  · simp only [SortOrder.ge]
    cases ha : isNaN a <;> cases hb : isNaN b <;> simp
    exact (le_total ha hb).symm

end LawfulSortOrder

/-- The comparisons of `Float` are transitive, and total on the numbers that are not NaN
(`Float.le_trans`, `Float.le_total`), so NumPy's sort orders, NaNs last, are total
preorders. -/
instance : LawfulSortOrder Float := LawfulSortOrder.ofFloat Float Float.isNaN Float.le_trans
  Float.le_total

/-- The comparisons of `Float32` are transitive, and total on the numbers that are not NaN, so
NumPy's sort orders, NaNs last, are total preorders. -/
instance : LawfulSortOrder Float32 := LawfulSortOrder.ofFloat Float32 Float32.isNaN Float32.le_trans
  Float32.le_total

/-- The size of a shape, split at an axis: the axes before it, the axis, and the axes after it. -/
theorem size_eq_lanes {s : Shape} {axis : Nat} (hax : axis < s.length) :
    s.size = size (s.take axis) * s.getD axis 0 * size (s.drop (axis + 1)) := by
  conv => lhs; rw [← List.take_append_drop axis s]
  rw [List.drop_eq_getElem_cons hax, size_append, size_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hax, Option.getD_some, Nat.mul_assoc]
theorem inBounds_take_drop_eraseIdx {s : Shape} {axis : Nat} (hax : axis < s.length) {i : List Nat}
    (hi : InBounds i (s.eraseIdx axis)) :
    InBounds (i.take axis) (s.take axis) ∧ InBounds (i.drop axis) (s.drop (axis + 1)) := by
  have hl : i.length = s.length - 1 := by rw [hi.length_eq, List.length_eraseIdx_of_lt hax]
  rw [List.eraseIdx_eq_take_drop_succ, ← List.take_append_drop axis i] at hi
  have hlen : (i.take axis).length = (s.take axis).length := by simp; lia
  exact ⟨hi.append_left hlen, by simpa using hi.append_right hlen⟩

/-- The row-major position of the entry of a lane: see `Storage.lanePos`. -/
theorem flatIndex_insertIdx {s : Shape} {axis : Nat} (hax : axis < s.length) {i : List Nat}
    (hi : InBounds i (s.eraseIdx axis)) (k : Nat) :
    flatIndex s (i.insertIdx axis k) = Storage.lanePos (s.getD axis 0) (size (s.drop (axis + 1)))
      (flatIndex (s.take axis) (i.take axis)) (flatIndex (s.drop (axis + 1)) (i.drop axis)) k := by
  have hl : i.length = s.length - 1 := by rw [hi.length_eq, List.length_eraseIdx_of_lt hax]
  have hlen : (i.take axis).length = (s.take axis).length := by simp; lia
  conv => lhs; rw [← List.take_append_drop axis s, List.drop_eq_getElem_cons hax]
  rw [List.insertIdx_eq_take_append_cons_drop (by lia), flatIndex_append hlen, flatIndex_cons_cons, size_cons,
    Storage.lanePos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some,
    Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem eraseIdx_insertIdx_getD {s : Shape} {axis : Nat} (hax : axis < s.length) {j : List Nat}
    (hj : InBounds j s) : (j.eraseIdx axis).insertIdx axis (j.getD axis 0) = j := by
  have hlen : axis < j.length := by rw [hj.length_eq]; exact hax
  rw [List.insertIdx_eraseIdx_eq_set hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    Option.getD_some, List.set_getElem_self]

/-! ### Lanes -/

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
  List.filterMap_range_eq_ofFn _ _ fun _ => getElem?_pos a _ _

theorem length_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) : (a.lane axis i).length = a.shape.getD axis 0 := by
  simp [lane_eq_ofFn a axis hi]

theorem getD_lt_length_lane (a : NDArray α) {axis : Nat} (hax : axis < a.ndim) {j : List Nat}
    (hj : InBounds j a.shape) : j.getD axis 0 < (a.lane axis (j.eraseIdx axis)).length := by
  rw [length_lane a axis (hj.eraseIdx axis)]
  exact getD_lt_of_inBounds hax hj

theorem getElem_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) (k : Nat) (hk : k < (a.lane axis i).length) :
    (a.lane axis i)[k] =
      a[i.insertIdx axis k]'(select_inBounds (by rwa [length_lane a axis hi] at hk) hi) := by
  simp [lane_eq_ofFn a axis hi]

/-- A lane of `a`, as a lane of its buffer (see `Storage.sortLanes`). -/
theorem lane_eq_laneA (a : NDArray α) {axis : Nat} (hax : axis < a.ndim) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    a.lane axis i = Storage.laneA a.toArray (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) (flatIndex (a.shape.take axis) (i.take axis))
      (flatIndex (a.shape.drop (axis + 1)) (i.drop axis)) := by
  unfold lane Storage.laneA
  apply List.filterMap_congr_left
  intro k hk
  have hin := select_inBounds (List.mem_range.1 hk) hi
  rw [getElem?_pos a _ hin, getElem_eq_toArray, ← flatIndex_insertIdx hax hi k,
    Array.getElem?_eq_getElem]

/-- Applies `f`, which must preserve lengths, to every lane of `a` along `axis` (`lane_mapLanes`):
the entry at `j` is the entry at position `j[axis]` of `f` of the lane through `j`. This is the
specification; the code is `mapLanesImpl`, which computes each lane once
(`mapLanes_eq_mapLanesImpl`). -/
@[expose] noncomputable def mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length)
    (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray β :=
  ofFn a.shape fun j hj =>
    (f (a.lane axis (j.eraseIdx axis)))[j.getD axis 0]'(by
      rw [hf]; exact getD_lt_length_lane a hax hj)

/-- `mapLanes`, computing each lane once: `f` of every lane is stored in an array of lanes. -/
def mapLanesImpl (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α)
    (axis : Nat) (hax : axis < a.ndim) : NDArray β :=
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

/-- The code of `mapLanes` computes `mapLanes`. -/
@[csimp] theorem mapLanes_eq_mapLanesImpl : @mapLanes = @mapLanesImpl := by
  funext α β _ _ f hf a axis hax
  apply NDArray.ext (by simp only [mapLanes, mapLanesImpl, shape_ofFn])
  intro j hj _
  have hj' : InBounds j a.shape := hj
  simp only [mapLanes, mapLanesImpl, getElem_ofFn, Array.getElem_ofFn, List.getElem_toArray,
    unflattenIndex_flatIndex (hj'.eraseIdx axis)]

/-! ### Sorting arrays -/

/-- Sorts every lane of `a` along `axis` with the stable merge sort for the comparison `le`: the
entry at `j` is the entry at position `j[axis]` of the lane through `j` sorted by `List.mergeSort le`
(written `List.mergeSortFuel`, which the kernel evaluates: `List.mergeSortFuel_eq_mergeSort`). This
is the specification; the code is `sortByImpl` (`sortBy_eq_sortByImpl`). -/
@[expose] noncomputable def sortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : NDArray α :=
  ofFn a.shape fun j hj =>
    let l := a.lane axis (j.eraseIdx axis)
    (l.mergeSortFuel le l.length)[j.getD axis 0]'(by
      rw [List.mergeSortFuel_eq_mergeSort le _ _ (Nat.le_refl _), List.length_mergeSort]
      exact getD_lt_length_lane a hax hj)

/-- `sortBy` on buffers: `Storage.sortLanes` runs the merge sort of `List.mergeSort` on every lane. -/
@[specialize]
def sortByImpl (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray α :=
  have h := size_eq_lanes (s := a.shape) hax
  ⟨a.shape, Storage.sortLanes le (Shape.size (a.shape.take axis)) (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) a.buf (by rw [a.size_buf, h]),
    by rw [Storage.size_sortLanes, a.size_buf]⟩

/-- Every lane of `sortByImpl` is the sorted lane. -/
theorem lane_sortByImpl (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.sortByImpl le axis hax).lane axis i = (a.lane axis i).mergeSort le := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.sortByImpl le axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_sortLanes le _ _ _ a.buf _ (flatIndex_lt hb.1) (flatIndex_lt hb.2)

/-- The code of `sortBy` computes `sortBy`. -/
@[csimp] theorem sortBy_eq_sortByImpl : @sortBy = @sortByImpl := by
  funext α _ le a axis hax
  apply NDArray.ext (by rw [sortBy, sortByImpl, shape_ofFn])
  intro j hj _
  have hj' : InBounds j a.shape := hj
  have hlen : j.getD axis 0 < (a.lane axis (j.eraseIdx axis)).length := getD_lt_length_lane a hax hj'
  simp only [sortBy, getElem_ofFn]
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.sortByImpl le axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_sortByImpl le a axis hax (hj'.eraseIdx axis),
      List.mergeSortFuel_eq_mergeSort le _ _ (Nat.le_refl _)]
  · rw [length_lane (a.sortByImpl le axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

/-- The positions of the entries of every lane of `a` along `axis`, in the order in which a stable
sort by `le` puts them: the entry at `j` is the entry at position `j[axis]` of `argsortList le` of the
lane through `j` (written `argsortListFuel`, which the kernel evaluates: `argsortListFuel_eq`). This
is the specification; the code is `argsortByImpl` (`argsortBy_eq_argsortByImpl`). -/
@[expose] noncomputable def argsortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : NDArray Nat :=
  ofFn a.shape fun j hj =>
    (argsortListFuel le (a.lane axis (j.eraseIdx axis)))[j.getD axis 0]'(by
      rw [argsortListFuel_eq, length_argsortList]
      exact getD_lt_length_lane a hax hj)

/-- `argsortBy` on buffers: `Storage.argsortLanes` sorts the positions of every lane with the merge
sort of `List.mergeSort`. -/
@[specialize]
def argsortByImpl (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) :
    NDArray Nat :=
  have h := size_eq_lanes (s := a.shape) hax
  ⟨a.shape, Storage.argsortLanes le (Shape.size (a.shape.take axis)) (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) a.buf (by rw [a.size_buf, h]),
    by rw [Storage.size_argsortLanes, a.size_buf]⟩

/-- Every lane of `argsortByImpl` is `argsortList` of the lane. -/
theorem lane_argsortByImpl (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.argsortByImpl le axis hax).lane axis i = argsortList le (a.lane axis i) := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.argsortByImpl le axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_argsortLanes le _ _ _ a.buf _ (flatIndex_lt hb.1) (flatIndex_lt hb.2)

/-- The code of `argsortBy` computes `argsortBy`. -/
@[csimp] theorem argsortBy_eq_argsortByImpl : @argsortBy = @argsortByImpl := by
  funext α _ le a axis hax
  apply NDArray.ext (by rw [argsortBy, argsortByImpl, shape_ofFn])
  intro j hj _
  have hj' : InBounds j a.shape := hj
  simp only [argsortBy, getElem_ofFn]
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.argsortByImpl le axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_argsortByImpl le a axis hax (hj'.eraseIdx axis), argsortListFuel_eq]
  · rw [length_lane (a.argsortByImpl le axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

end NDArray

/-! ### The array API's `sort` and `argsort` -/

namespace NDArray

variable {α : Type u} [Storage α] [SortOrder α]

/-- Sorts every lane of `a` along `axis`, in NumPy's ascending order, or descending order if
`descending`. The sort is stable: entries that compare as equal keep their order, also in
descending sorts, as in NumPy. For floats, NaNs come last in both orders. -/
@[expose, specialize]
def sort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool := false) :
    NDArray α :=
  if descending then a.sortBy SortOrder.ge axis hax else a.sortBy SortOrder.le axis hax

/-- The positions of the entries of every lane of `a` along `axis` in the order of `sort`, as NumPy's
`argsort` (whose result has the data type `int64`). -/
@[expose, specialize]
def argsort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool := false) :
    NDArray Nat :=
  if descending then a.argsortBy SortOrder.ge axis hax else a.argsortBy SortOrder.le axis hax

/-- `sort` as in NumPy: along `axis`, possibly negative, or of the flattened array if `axis` is
`none`. Returns `none` for an axis out of range, in particular for 0-dimensional arrays. The sort is
always stable, which the array API allows when `stable` is `false`. -/
@[expose, specialize]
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
@[expose, specialize]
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
@[specialize]
def sort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) : NDArray α :=
  getOrPanic (a.sort? axis descending) "sort: axis out of range"

/-- `argsort` as in NumPy. Panics for an axis out of range. -/
@[specialize]
def argsort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) :
    NDArray Nat :=
  getOrPanic (a.argsort? axis descending) "argsort: axis out of range"

end NDArray

end Numeric
