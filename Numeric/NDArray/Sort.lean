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
public import Numeric.NDArray.Sort.Defs
public import Numeric.NDArray.Sort.Impl
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort.Impl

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

`SortOrder α` (`Numeric.NDArray.Sort.Defs`) gives NumPy's orders, ascending and descending, used
by `sort` and `argsort`. For floats NaNs come last in both orders, as in NumPy. The orders are total
preorders, a law of the class: core defines the comparisons of floats through a logical model, from
which `Numeric.Properties.FloatOrder` proves that `≤` is transitive, and total on the numbers that are
not NaN; with NaNs last, the orders are then total preorders (`SortOrder.ofFloat`). `LawfulSortOrder α`,
which every `SortOrder` satisfies, names these laws in the theorems on the order of the results
(`pairwise_lane_sort`, `sublist_lane_argsort`). So sorting an array of floats sorts each lane, NaNs
last, and `argsort` is stable.

The code does not build lists: `Storage.sortLanes` gathers the lanes one after the other in a
work buffer, runs on each of them the merge sort of `List.mergeSort` (the same splits and merges,
in place, with scratch space after the lanes: `Storage.sortSeg`), and scatters them back. Since
it makes the same comparisons as `List.mergeSort`, it gives the same result for every comparison,
transitive or not (`Storage.laneA_sortLanes`); `Storage.argsortLanes` sorts the entries of each lane
together with their positions in the same way (`Storage.laneA_argsortLanes`). For a total preorder,
which NumPy's orders are, the result of a stable sort is determined, and the kernels take shortcuts
that give it: they skip the merges of runs already in order, leave a lane already in order as it is,
and reverse a lane whose entries strictly decrease. Sorted, reversed and constant lanes then take a
linear time.

`mapLanes`, `sortBy`, `argsortBy`, `sort` and `argsort` are specifications, which the kernel
evaluates: each entry is read from the lane through it, sorted with `List.mergeSortFuel`
(`argsortListFuel` for `argsortBy`). Their code is in the twins `mapLanesImpl`, `sortByImpl`,
`argsortByImpl`, `sortImpl` and `argsortImpl`, in `Numeric.NDArray.Sort.Impl`; the lanes are defined in
`Numeric.NDArray.Sort.Defs`. `sort?` and `argsort?` are compositions of them, exposed so that the
kernel evaluates them too. -/

public section

universe u v

namespace Numeric

open Shape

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

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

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

/-- Every lane of `sortLanesImpl` is the sorted lane. -/
theorem lane_sortLanesImpl (le : α → α → Bool) (lawful : Bool)
    (hlaw : lawful = true → Storage.IsTotalPreorder le) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.sortLanesImpl le lawful axis hax).lane axis i = (a.lane axis i).mergeSort le := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.sortLanesImpl le lawful axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_sortLanes le lawful hlaw _ _ _ a.buf _ (flatIndex_lt hb.1) (flatIndex_lt hb.2)

/-- `sortLanesImpl` computes `sortBy`. -/
theorem sortLanesImpl_eq (le : α → α → Bool) (lawful : Bool)
    (hlaw : lawful = true → Storage.IsTotalPreorder le) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : a.sortLanesImpl le lawful axis hax = a.sortBy le axis hax := by
  apply NDArray.ext (by rw [sortBy, sortLanesImpl, shape_ofFn])
  intro j hj _
  have hj' : InBounds j a.shape := hj
  simp only [sortBy, getElem_ofFn]
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.sortLanesImpl le lawful axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_sortLanesImpl le lawful hlaw a axis hax (hj'.eraseIdx axis),
      List.mergeSortFuel_eq_mergeSort le _ _ (Nat.le_refl _)]
  · rw [length_lane (a.sortLanesImpl le lawful axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

/-- The code of `sortBy` computes `sortBy`. -/
@[csimp] theorem sortBy_eq_sortByImpl : @sortBy = @sortByImpl := by
  funext α _ le a axis hax
  exact (sortLanesImpl_eq le false (by simp) a axis hax).symm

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

/-- Every lane of `argsortLanesImpl` is `argsortList` of the lane. -/
theorem lane_argsortLanesImpl (le : α → α → Bool) (lawful : Bool)
    (hlaw : lawful = true → Storage.IsTotalPreorder le) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.argsortLanesImpl le lawful axis hax).lane axis i = argsortList le (a.lane axis i) := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.argsortLanesImpl le lawful axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_argsortLanes le lawful hlaw _ _ _ a.buf _ (flatIndex_lt hb.1)
    (flatIndex_lt hb.2)

/-- `argsortLanesImpl` computes `argsortBy`. -/
theorem argsortLanesImpl_eq (le : α → α → Bool) (lawful : Bool)
    (hlaw : lawful = true → Storage.IsTotalPreorder le) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : a.argsortLanesImpl le lawful axis hax = a.argsortBy le axis hax := by
  apply NDArray.ext (by rw [argsortBy, argsortLanesImpl, shape_ofFn])
  intro j hj _
  have hj' : InBounds j a.shape := hj
  simp only [argsortBy, getElem_ofFn]
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.argsortLanesImpl le lawful axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_argsortLanesImpl le lawful hlaw a axis hax (hj'.eraseIdx axis),
      argsortListFuel_eq]
  · rw [length_lane (a.argsortLanesImpl le lawful axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

/-- The code of `argsortBy` computes `argsortBy`. -/
@[csimp] theorem argsortBy_eq_argsortByImpl : @argsortBy = @argsortByImpl := by
  funext α _ le a axis hax
  exact (argsortLanesImpl_eq le false (by simp) a axis hax).symm

end NDArray

/-! ### The array API's `sort` and `argsort` -/

namespace NDArray

variable {α : Type u} [Storage α] [SortOrder α]

/-- Sorts every lane of `a` along `axis`, in NumPy's ascending order, or descending order if
`descending`. The sort is stable: entries that compare as equal keep their order, also in
descending sorts, as in NumPy. For floats, NaNs come last in both orders. This is the specification;
the code is `sortImpl`, which skips the merges of runs already in order (`sort_eq_sortImpl`). -/
@[expose] noncomputable def sort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool := false) : NDArray α :=
  if descending then a.sortBy SortOrder.ge axis hax else a.sortBy SortOrder.le axis hax

/-- The code of `sort` computes `sort`. -/
@[csimp] theorem sort_eq_sortImpl : @sort = @sortImpl := by
  funext α _ _ a axis hax descending
  cases descending
  · exact (sortLanesImpl_eq _ true (fun _ => SortOrder.isTotalPreorder_le) a axis hax).symm
  · exact (sortLanesImpl_eq _ true (fun _ => SortOrder.isTotalPreorder_ge) a axis hax).symm

/-- The positions of the entries of every lane of `a` along `axis` in the order of `sort`, as NumPy's
`argsort` (whose result has the data type `int64`). This is the specification; the code is
`argsortImpl` (`argsort_eq_argsortImpl`). -/
@[expose] noncomputable def argsort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool := false) : NDArray Nat :=
  if descending then a.argsortBy SortOrder.ge axis hax else a.argsortBy SortOrder.le axis hax

/-- The code of `argsort` computes `argsort`. -/
@[csimp] theorem argsort_eq_argsortImpl : @argsort = @argsortImpl := by
  funext α _ _ a axis hax descending
  cases descending
  · exact (argsortLanesImpl_eq _ true (fun _ => SortOrder.isTotalPreorder_le) a axis hax).symm
  · exact (argsortLanesImpl_eq _ true (fun _ => SortOrder.isTotalPreorder_ge) a axis hax).symm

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
