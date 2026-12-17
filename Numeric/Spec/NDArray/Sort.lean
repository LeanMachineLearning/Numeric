/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.NDArray.Sort
import all Numeric.NDArray.Sort
public import Numeric.Spec.NDArray.Join
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Sort`

The theorems about the definitions of `Numeric.NDArray.Sort`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Sort`.

* `lane_sortBy`, `lane_argsortBy`: every lane of `sortBy le` is the lane of the input sorted by
  `List.mergeSort le`, and every lane of `argsortBy le` lists the positions in that order;
  `getElem_sortBy`, `getElem_argsortBy` give the entries.
* `lane_sortBy_perm`, `lane_argsortBy_perm`: the lanes are permutations of the input lanes and of
  the positions.
* `getElem_sortBy_eq`: `sort a = take_along_axis a (argsort a)`.
* `pairwise_lane_sortBy`, `sublist_lane_argsortBy`: for a transitive and total `le`, every lane is
  sorted and `argsort` is stable.
* `pairwise_lane_sort`, `sublist_lane_argsort`: the same for NumPy's orders, for every
  `LawfulSortOrder`: the integer types, `Bool`, `Float` and `Float32`.
* `pairwise_lane_sort_float`, `pairwise_lane_sort_float32`: for floats, every lane of `sort` has its
  numbers in order (ascending or descending), followed by its NaNs.
* `sort?_eq`, `argsort?_eq`, `sort?_none`: `sort?` and `argsort?` succeed along a valid axis.
-/

public section

universe u v

namespace Numeric

open Shape

namespace SortOrder

variable {α : Type u}

/-- In NumPy's ascending order on floats, `x` comes before `y` when `y` is NaN, or `x` is a number
`≤ y`. -/
theorem ofFloat_le_iff [LE α] [DecidableLE α] (isNaN : α → Bool) (x y : α) :
    (SortOrder.ofFloat α isNaN).le x y = true ↔ isNaN y = true ∨ (isNaN x = false ∧ x ≤ y) := by
  show (if isNaN x then isNaN y else isNaN y || decide (x ≤ y)) = true ↔ _
  cases isNaN x <;> cases isNaN y <;> simp

/-- In NumPy's descending order on floats, `x` comes before `y` when `y` is NaN, or `x` is a number
`≥ y`. -/
theorem ofFloat_ge_iff [LE α] [DecidableLE α] (isNaN : α → Bool) (x y : α) :
    (SortOrder.ofFloat α isNaN).ge x y = true ↔ isNaN y = true ∨ (isNaN x = false ∧ y ≤ x) := by
  show (if isNaN x then isNaN y else isNaN y || decide (y ≤ x)) = true ↔ _
  cases isNaN x <;> cases isNaN y <;> simp

end SortOrder

namespace LawfulSortOrder

variable {α : Type u} [SortOrder α] [LawfulSortOrder α]

theorem cmp_trans (descending : Bool) :
    ∀ a b c : α, SortOrder.cmp descending a b → SortOrder.cmp descending b c →
      SortOrder.cmp descending a c := by
  cases descending
  · exact le_trans
  · exact ge_trans

theorem cmp_total (descending : Bool) :
    ∀ a b : α, SortOrder.cmp descending a b || SortOrder.cmp descending b a := by
  cases descending
  · exact le_total
  · exact ge_total

end LawfulSortOrder

section Lists

variable {α : Type u} (le : α → α → Bool) (l : List α)

/-- The positions given by `argsortList` are a permutation of the positions of `l`. -/
theorem argsortList_perm : (argsortList le l).Perm (List.range l.length) := by
  unfold argsortList
  have := (List.mergeSort_perm l.zipIdx fun p q => le p.1 q.1).map (·.2)
  rw [List.zipIdx_map_snd, List.range'_eq_map_range] at this
  simpa using this

theorem argsortList_lt {k : Nat} (hk : k < (argsortList le l).length) :
    (argsortList le l)[k] < l.length := by
  have := (argsortList_perm le l).subset (List.getElem_mem hk)
  simpa using this

/-- The entry of `l` at the `k`-th position given by `argsortList` is the `k`-th entry of the sorted
list. -/
theorem getElem_getElem_argsortList {k : Nat} (hk : k < (argsortList le l).length) :
    l[(argsortList le l)[k]]'(argsortList_lt le l hk) = (l.mergeSort le)[k]'(by simpa using hk) := by
  have hk' : k < (l.zipIdx.mergeSort fun p q => le p.1 q.1).length := by simpa using hk
  obtain ⟨_, h⟩ := List.mem_zipIdx' (List.mem_mergeSort.1 (List.getElem_mem hk'))
  simp only [List.get_eq_getElem] at h
  simp only [argsortList, List.getElem_map]
  rw [← h]
  simp only [← List.map_fst_mergeSort_zipIdx le l, List.getElem_map]

/-- `argsortList` is stable: when `p < q` and `l[p]` comes before `l[q]` for `le` (for instance,
when they compare as equal), position `p` comes before position `q`. -/
theorem sublist_argsortList (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) {p q : Nat} (hpq : p < q) (hq : q < l.length)
    (h : le (l[p]'(by lia)) l[q]) : [p, q].Sublist (argsortList le l) := by
  have hsub := List.pair_getElem_sublist l.zipIdx hpq (by simpa using hq)
  have := List.pair_sublist_mergeSort (le := fun p q : α × Nat => le p.1 q.1)
    (fun a b c hab hbc => trans _ _ _ hab hbc) (fun a b => total _ _) (by simpa using h) hsub
  have := this.map (·.2)
  simpa [argsortList] using this

end Lists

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

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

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

@[simp] theorem shape_mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length)
    (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : (a.mapLanes f hf axis hax).shape = a.shape := by rfl

/-- The entry of `mapLanes f` at `j` is the entry at position `j[axis]` of `f` of the lane through
`j`. -/
theorem getElem_mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α)
    (axis : Nat) (hax : axis < a.ndim) (j : List Nat) (hj : InBounds j (a.mapLanes f hf axis hax).shape) :
    (a.mapLanes f hf axis hax)[j] =
      (f (a.lane axis (j.eraseIdx axis)))[j.getD axis 0]'(by
        rw [hf]; exact getD_lt_length_lane a hax hj) := by
  have hj' : InBounds j a.shape := hj
  simp only [mapLanes, getElem_ofFn, Array.getElem_ofFn, List.getElem_toArray,
    unflattenIndex_flatIndex (hj'.eraseIdx axis)]

/-- The lanes of `mapLanes f` are the images by `f` of the lanes of `a`. -/
theorem lane_mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α)
    (axis : Nat) (hax : axis < a.ndim) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.mapLanes f hf axis hax).lane axis i = f (a.lane axis i) := by
  have hlen : axis ≤ i.length := by
    rw [hi.length_eq, List.length_eraseIdx_of_lt hax]; simp only [ndim] at hax; lia
  have hl : ((a.mapLanes f hf axis hax).lane axis i).length = (f (a.lane axis i)).length := by
    rw [hf, length_lane (a.mapLanes f hf axis hax) axis hi, length_lane _ axis hi]; rfl
  apply List.ext_getElem hl
  intro k hk _
  rw [getElem_lane (a.mapLanes f hf axis hax) axis hi, getElem_mapLanes]
  simp only [List.eraseIdx_insertIdx_self, List.getD_insertIdx_self k hlen]

variable (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)

@[simp] theorem shape_sortBy : (a.sortBy le axis hax).shape = a.shape := by rfl

@[simp] theorem shape_argsortBy : (a.argsortBy le axis hax).shape = a.shape := by rfl

variable {i : List Nat}

/-- Every lane of the sorted array is the sorted lane. -/
theorem lane_sortBy (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.sortBy le axis hax).lane axis i = (a.lane axis i).mergeSort le := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.sortBy le axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_sortLanes le _ _ _ a.buf _ (flatIndex_lt hb.1) (flatIndex_lt hb.2)

/-- Every lane of `argsortBy` is `argsortList` of the lane. -/
theorem lane_argsortBy (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.argsortBy le axis hax).lane axis i = argsortList le (a.lane axis i) := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.argsortBy le axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_argsortLanes le _ _ _ a.buf _ (flatIndex_lt hb.1) (flatIndex_lt hb.2)

theorem getElem_sortBy (j : List Nat) (hj : InBounds j (a.sortBy le axis hax).shape) :
    (a.sortBy le axis hax)[j] =
      ((a.lane axis (j.eraseIdx axis)).mergeSort le)[j.getD axis 0]'(by
        rw [List.length_mergeSort]; exact getD_lt_length_lane a hax hj) := by
  have hj' : InBounds j a.shape := hj
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.sortBy le axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_sortBy le a axis hax (hj'.eraseIdx axis)]
  · rw [length_lane (a.sortBy le axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

theorem getElem_argsortBy (j : List Nat) (hj : InBounds j (a.argsortBy le axis hax).shape) :
    (a.argsortBy le axis hax)[j] =
      (argsortList le (a.lane axis (j.eraseIdx axis)))[j.getD axis 0]'(by
        rw [length_argsortList]; exact getD_lt_length_lane a hax hj) := by
  have hj' : InBounds j a.shape := hj
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.argsortBy le axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_argsortBy le a axis hax (hj'.eraseIdx axis)]
  · rw [length_lane (a.argsortBy le axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

/-- Every lane of the sorted array is a permutation of the lane of `a`. -/
theorem lane_sortBy_perm (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sortBy le axis hax).lane axis i).Perm (a.lane axis i) := by
  rw [lane_sortBy le a axis hax hi]
  exact List.mergeSort_perm _ _

/-- Every lane of the sorted array is sorted, when `le` is transitive and total. -/
theorem pairwise_lane_sortBy (hi : InBounds i (a.shape.eraseIdx axis)) (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) :
    ((a.sortBy le axis hax).lane axis i).Pairwise fun x y => le x y := by
  rw [lane_sortBy le a axis hax hi]
  exact List.pairwise_mergeSort trans total _

/-- Every lane of `argsortBy` is a permutation of the positions along `axis`. -/
theorem lane_argsortBy_perm (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.argsortBy le axis hax).lane axis i).Perm (List.range (a.shape.getD axis 0)) := by
  rw [lane_argsortBy le a axis hax hi, ← length_lane a axis hi]
  exact argsortList_perm le _

/-- `argsortBy` is stable: along every lane, when `p < q` and the entry at `p` comes before the entry
at `q` for `le` (for instance, when they compare as equal), position `p` comes before position `q`. -/
theorem sublist_lane_argsortBy (hi : InBounds i (a.shape.eraseIdx axis)) (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) {p q : Nat} (hpq : p < q) (hq : q < a.shape.getD axis 0)
    (h : le (a[i.insertIdx axis p]'(select_inBounds (by lia) hi))
      (a[i.insertIdx axis q]'(select_inBounds hq hi))) :
    [p, q].Sublist ((a.argsortBy le axis hax).lane axis i) := by
  rw [lane_argsortBy le a axis hax hi]
  refine sublist_argsortList le _ trans total hpq (by rwa [length_lane a axis hi]) ?_
  rwa [getElem_lane a axis hi, getElem_lane a axis hi]

theorem argsortBy_lt (j : List Nat) (hj : InBounds j (a.argsortBy le axis hax).shape) :
    (a.argsortBy le axis hax)[j] < a.shape.getD axis 0 := by
  have hj' : InBounds j a.shape := hj
  rw [getElem_argsortBy, ← length_lane a axis (hj'.eraseIdx axis)]
  exact argsortList_lt le _ _

theorem inBounds_set_argsortBy (j : List Nat) (hj : InBounds j (a.argsortBy le axis hax).shape) :
    InBounds (j.set axis (a.argsortBy le axis hax)[j]) a.shape := by
  have hj' : InBounds j a.shape := hj
  have := hj'.set (k := axis) (argsortBy_lt le a axis hax j hj)
  have hax' : axis < a.shape.length := hax
  have e : a.shape.set axis (a.shape.getD axis 0) = a.shape := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some,
      List.set_getElem_self]
  rwa [e] at this

/-- `sort` is `take_along_axis` of `argsort`: the entry of the sorted array at `j` is the entry of `a`
at `j` with its coordinate along `axis` replaced by the entry of `argsortBy` at `j`. -/
theorem getElem_sortBy_eq (j : List Nat) (hj : InBounds j (a.sortBy le axis hax).shape) :
    (a.sortBy le axis hax)[j] =
      a[j.set axis (a.argsortBy le axis hax)[j]]'(inBounds_set_argsortBy le a axis hax j (by simpa using hj)) := by
  have hj' : InBounds j a.shape := hj
  have hlen : axis < j.length := by rw [hj'.length_eq]; exact hax
  rw [getElem_sortBy, getElem_congr (List.insertIdx_eraseIdx_eq_set hlen _).symm,
    ← getElem_lane a axis (hj'.eraseIdx axis)]
  · simp only [getElem_argsortBy le a axis hax j hj]
    exact (getElem_getElem_argsortList le _ _).symm
  · rw [length_lane a axis (hj'.eraseIdx axis)]
    exact argsortBy_lt le a axis hax j hj

end NDArray

/-! ### The array API's `sort` and `argsort` -/

namespace NDArray

variable {α : Type u} [Storage α] [SortOrder α]

theorem sort_eq_sortBy (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool) :
    a.sort axis hax descending = a.sortBy (SortOrder.cmp descending) axis hax := by
  cases descending <;> rfl

theorem argsort_eq_argsortBy (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) :
    a.argsort axis hax descending = a.argsortBy (SortOrder.cmp descending) axis hax := by
  cases descending <;> rfl

/-- For a lawful sort order, every lane of `sort` is sorted, ascending or descending. This applies to
the integer types, `Bool`, `Float` and `Float32` (see `pairwise_lane_sort_float`). -/
theorem pairwise_lane_sort [LawfulSortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sort axis hax descending).lane axis i).Pairwise fun x y =>
      SortOrder.cmp descending x y := by
  rw [sort_eq_sortBy]
  exact pairwise_lane_sortBy _ a axis hax hi (LawfulSortOrder.cmp_trans descending)
    (LawfulSortOrder.cmp_total descending)

/-- For a lawful sort order, `argsort` is stable, ascending or descending: when `p < q` and the entry
at `p` may come before the entry at `q` (for instance, when they are equal), `p` comes before `q`.
This applies to the integer types, `Bool`, `Float` and `Float32`; for floats, two NaNs compare both
ways, so their positions keep their order. -/
theorem sublist_lane_argsort [LawfulSortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) {p q : Nat}
    (hpq : p < q) (hq : q < a.shape.getD axis 0)
    (h : SortOrder.cmp descending (a[i.insertIdx axis p]'(select_inBounds (by lia) hi))
      (a[i.insertIdx axis q]'(select_inBounds hq hi))) :
    [p, q].Sublist ((a.argsort axis hax descending).lane axis i) := by
  rw [argsort_eq_argsortBy]
  exact sublist_lane_argsortBy _ a axis hax hi (LawfulSortOrder.cmp_trans descending)
    (LawfulSortOrder.cmp_total descending) hpq hq h

/-- Every lane of `sort` of an array of `Float`, ascending or descending, is sorted with the NaNs
last: of two entries `x` before `y`, either `y` is NaN, or `x` is a number and `x ≤ y` (`y ≤ x` when
descending). -/
theorem pairwise_lane_sort_float (a : NDArray Float) (axis : Nat)
    (hax : axis < a.ndim) (descending : Bool) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sort axis hax descending).lane axis i).Pairwise fun x y =>
      y.isNaN = true ∨ (x.isNaN = false ∧ if descending then y ≤ x else x ≤ y) := by
  refine (pairwise_lane_sort a axis hax descending hi).imp fun h => ?_
  cases descending
  · exact (SortOrder.ofFloat_le_iff _ _ _).1 h
  · exact (SortOrder.ofFloat_ge_iff _ _ _).1 h

/-- Every lane of `sort` of an array of `Float32`, ascending or descending, is sorted with the NaNs
last: of two entries `x` before `y`, either `y` is NaN, or `x` is a number and `x ≤ y` (`y ≤ x` when
descending). -/
theorem pairwise_lane_sort_float32 (a : NDArray Float32) (axis : Nat)
    (hax : axis < a.ndim) (descending : Bool) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sort axis hax descending).lane axis i).Pairwise fun x y =>
      y.isNaN = true ∨ (x.isNaN = false ∧ if descending then y ≤ x else x ≤ y) := by
  refine (pairwise_lane_sort a axis hax descending hi).imp fun h => ?_
  cases descending
  · exact (SortOrder.ofFloat_le_iff _ _ _).1 h
  · exact (SortOrder.ofFloat_ge_iff _ _ _).1 h

theorem sort?_none (a : NDArray α) (descending stable : Bool) :
    a.sort? none descending stable = some (a.flatten.sort 0 (by simp [flatten, ndim]) descending) := by rfl

/-- `sort?` succeeds along a valid axis. -/
theorem sort?_eq {a : NDArray α} {ax : Int} {k : Nat} (hk : normalizeAxis a.ndim ax = some k)
    (descending stable : Bool) :
    a.sort? (some ax) descending stable = some (a.sort k (normalizeAxis_lt hk) descending) := by
  simp only [sort?]
  split
  · rename_i h; rw [hk] at h; cases h
  · rename_i k' h; rw [hk] at h; cases h; rfl

/-- `argsort?` succeeds along a valid axis of an array with axes. -/
theorem argsort?_eq {a : NDArray α} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (descending stable : Bool) :
    a.argsort? (some ax) descending stable = some (a.argsort k (normalizeAxis_lt hk) descending) := by
  simp only [argsort?, hnd, ↓reduceIte]
  split
  · rename_i h; rw [hk] at h; cases h
  · rename_i k' h; rw [hk] at h; cases h; rfl

/-- `sort!` is the result of `sort?` when it succeeds. -/
theorem sort!_eq {a b : NDArray α} {axis : Option Int} {descending : Bool}
    (h : a.sort? axis descending = some b) : a.sort! axis descending = b := by
  simp [sort!, h, getOrPanic]

/-- `argsort!` is the result of `argsort?` when it succeeds. -/
theorem argsort!_eq {a : NDArray α} {b : NDArray Nat} {axis : Option Int} {descending : Bool}
    (h : a.argsort? axis descending = some b) : a.argsort! axis descending = b := by
  simp [argsort!, h, getOrPanic]

end NDArray

end Numeric
