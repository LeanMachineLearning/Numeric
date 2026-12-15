/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join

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

@[expose] public section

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
def cmp [SortOrder α] (descending : Bool) : α → α → Bool := if descending then ge else le

/-- The sort orders of a type with a decidable order `≤`. -/
@[reducible] def ofLE (α : Type u) [LE α] [DecidableLE α] : SortOrder α where
  le x y := decide (x ≤ y)
  ge x y := decide (y ≤ x)

/-- NumPy's sort orders on floats: NaNs come last, in both orders. -/
@[reducible] def ofFloat (α : Type u) [LE α] [DecidableLE α] (isNaN : α → Bool) : SortOrder α where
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
def argsortList {α : Type u} (le : α → α → Bool) (l : List α) : List Nat :=
  (l.zipIdx.mergeSort fun p q => le p.1 q.1).map (·.2)

section Lists

variable {α : Type u} (le : α → α → Bool) (l : List α)

theorem map_fst_mergeSort_zipIdx :
    (l.zipIdx.mergeSort fun p q => le p.1 q.1).map (·.1) = l.mergeSort le := by
  rw [List.map_mergeSort (s := le) (fun _ _ _ _ => rfl), List.zipIdx_map_fst]

@[simp] theorem length_argsortList : (argsortList le l).length = l.length := by
  simp [argsortList]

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

theorem getElem_snd_of_mem_zipIdx {l : List α} {p : α × Nat} (h : p ∈ l.zipIdx) :
    ∃ hp : p.2 < l.length, l[p.2] = p.1 := by
  obtain ⟨x, i⟩ := p
  exact ⟨(List.mem_zipIdx' h).1, (List.mem_zipIdx' h).2.symm⟩

/-- The entry of `l` at the `k`-th position given by `argsortList` is the `k`-th entry of the sorted
list. -/
theorem getElem_getElem_argsortList {k : Nat} (hk : k < (argsortList le l).length) :
    l[(argsortList le l)[k]]'(argsortList_lt le l hk) = (l.mergeSort le)[k]'(by simpa using hk) := by
  have hk' : k < (l.zipIdx.mergeSort fun p q => le p.1 q.1).length := by simpa using hk
  obtain ⟨_, h⟩ := getElem_snd_of_mem_zipIdx (List.mem_mergeSort.1 (List.getElem_mem hk'))
  simp only [argsortList, List.getElem_map]
  rw [h]
  simp only [← map_fst_mergeSort_zipIdx le l, List.getElem_map]

/-- A sorted list is sorted, when `le` is transitive and total. -/
theorem pairwise_mergeSort' (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) : (l.mergeSort le).Pairwise fun a b => le a b :=
  List.pairwise_mergeSort trans total l

theorem pair_sublist {β : Type v} (l : List β) {p q : Nat} (hpq : p < q) (hq : q < l.length) :
    [l[p], l[q]].Sublist l := by
  have hp : l[p] ∈ l.take q := List.mem_take_iff_getElem.2 ⟨p, by grind, rfl⟩
  have h2 : [l[q]].Sublist (l.drop q) := by
    rw [List.drop_eq_getElem_cons hq]; exact (List.nil_sublist _).cons_cons _
  have := (List.singleton_sublist.2 hp).append h2
  simpa [List.take_append_drop] using this

/-- `argsortList` is stable: when `p < q` and `l[p]` comes before `l[q]` for `le` (for instance,
when they compare as equal), position `p` comes before position `q`. -/
theorem sublist_argsortList (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) {p q : Nat} (hpq : p < q) (hq : q < l.length)
    (h : le (l[p]'(by lia)) l[q]) : [p, q].Sublist (argsortList le l) := by
  have hsub := pair_sublist l.zipIdx hpq (by simpa using hq)
  have := List.pair_sublist_mergeSort (le := fun p q : α × Nat => le p.1 q.1)
    (fun a b c hab hbc => trans _ _ _ hab hbc) (fun a b => total _ _) (by simpa using h) hsub
  have := this.map (·.2)
  simpa [argsortList] using this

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

theorem insertIdx_getD {i : List Nat} {axis : Nat} (x : Nat) (h : axis ≤ i.length) :
    (i.insertIdx axis x).getD axis 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [List.length_insertIdx, h]; lia)]
  simp

theorem eraseIdx_insertIdx_eq_set {j : List Nat} {axis : Nat} (h : axis < j.length) (x : Nat) :
    (j.eraseIdx axis).insertIdx axis x = j.set axis x := by
  apply List.ext_getElem
  · simp [List.length_insertIdx, List.length_eraseIdx_of_lt h]; lia
  · intro k h1 h2
    simp only [List.getElem_insertIdx, List.getElem_eraseIdx, List.getElem_set]
    split
    · split
      · lia
      · rfl
    · split
      · rename_i h3 h4; simp only [h4, ↓reduceIte]
      · split
        · lia
        · split
          · lia
          · congr 1; lia

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The lane of `a` along `axis` through `i`, a multi-index of the other axes: the list of the
entries of `a` at `i` with `k` inserted at position `axis`, for `k` below the length of `axis`
(`lane_eq_ofFn`). -/
def lane (a : NDArray α) (axis : Nat) (i : List Nat) : List α :=
  (List.range (a.shape.getD axis 0)).filterMap fun k => a[i.insertIdx axis k]?

theorem lane_eq_ofFn (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    a.lane axis i =
      List.ofFn fun k : Fin (a.shape.getD axis 0) => a[i.insertIdx axis k]'(select_inBounds k.2 hi) :=
  filterMap_range_eq_ofFn _ _ fun _ => getElem?_pos a _ _

theorem length_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) : (a.lane axis i).length = a.shape.getD axis 0 := by
  simp [lane_eq_ofFn a axis hi]

theorem getElem_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) (k : Nat) (hk : k < (a.lane axis i).length) :
    (a.lane axis i)[k] =
      a[i.insertIdx axis k]'(select_inBounds (by rwa [length_lane a axis hi] at hk) hi) := by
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

@[simp] theorem shape_mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length)
    (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : (a.mapLanes f hf axis hax).shape = a.shape :=
  rfl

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
  simp only [List.eraseIdx_insertIdx_self, insertIdx_getD k hlen]

/-! ### Sorting arrays -/

/-- Sorts every lane of `a` along `axis` with the stable merge sort for the comparison `le`. -/
def sortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray α :=
  a.mapLanes (·.mergeSort le) (fun _ => List.length_mergeSort ..) axis hax

/-- The positions of the entries of every lane of `a` along `axis`, in the order in which a stable
sort by `le` puts them. -/
def argsortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray Nat :=
  a.mapLanes (argsortList le) (length_argsortList le) axis hax

variable (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)

@[simp] theorem shape_sortBy : (a.sortBy le axis hax).shape = a.shape := rfl

@[simp] theorem shape_argsortBy : (a.argsortBy le axis hax).shape = a.shape := rfl

theorem getElem_sortBy (j : List Nat) (hj : InBounds j (a.sortBy le axis hax).shape) :
    (a.sortBy le axis hax)[j] =
      ((a.lane axis (j.eraseIdx axis)).mergeSort le)[j.getD axis 0]'(by
        rw [List.length_mergeSort]; exact getD_lt_length_lane a hax hj) :=
  getElem_mapLanes _ _ a axis hax j hj

theorem getElem_argsortBy (j : List Nat) (hj : InBounds j (a.argsortBy le axis hax).shape) :
    (a.argsortBy le axis hax)[j] =
      (argsortList le (a.lane axis (j.eraseIdx axis)))[j.getD axis 0]'(by
        rw [length_argsortList]; exact getD_lt_length_lane a hax hj) :=
  getElem_mapLanes _ _ a axis hax j hj

variable {i : List Nat}

/-- Every lane of the sorted array is the sorted lane. -/
theorem lane_sortBy (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.sortBy le axis hax).lane axis i = (a.lane axis i).mergeSort le :=
  lane_mapLanes _ _ a axis hax hi

/-- Every lane of `argsortBy` is `argsortList` of the lane. -/
theorem lane_argsortBy (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.argsortBy le axis hax).lane axis i = argsortList le (a.lane axis i) :=
  lane_mapLanes _ _ a axis hax hi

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
      a[j.set axis (a.argsortBy le axis hax)[j]]'(inBounds_set_argsortBy le a axis hax j hj) := by
  have hj' : InBounds j a.shape := hj
  have hlen : axis < j.length := by rw [hj'.length_eq]; exact hax
  rw [getElem_sortBy, getElem_congr (eraseIdx_insertIdx_eq_set hlen _).symm,
    ← getElem_lane a axis (hj'.eraseIdx axis)]
  · simp only [getElem_argsortBy le a axis hax j hj]
    exact (getElem_getElem_argsortList le _ _).symm
  · rw [length_lane a axis (hj'.eraseIdx axis)]
    exact argsortBy_lt le a axis hax j hj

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

/-- For a lawful sort order, every lane of `sort` is sorted, ascending or descending. -/
theorem pairwise_lane_sort [LawfulSortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sort axis hax descending).lane axis i).Pairwise fun x y => SortOrder.cmp descending x y :=
  pairwise_lane_sortBy _ a axis hax hi (LawfulSortOrder.cmp_trans descending)
    (LawfulSortOrder.cmp_total descending)

/-- For a lawful sort order, `argsort` is stable, ascending or descending. -/
theorem sublist_lane_argsort [LawfulSortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) {p q : Nat}
    (hpq : p < q) (hq : q < a.shape.getD axis 0)
    (h : SortOrder.cmp descending (a[i.insertIdx axis p]'(select_inBounds (by lia) hi))
      (a[i.insertIdx axis q]'(select_inBounds hq hi))) :
    [p, q].Sublist ((a.argsort axis hax descending).lane axis i) :=
  sublist_lane_argsortBy _ a axis hax hi (LawfulSortOrder.cmp_trans descending)
    (LawfulSortOrder.cmp_total descending) hpq hq h

theorem sort?_none (a : NDArray α) (descending stable : Bool) :
    a.sort? none descending stable = some (a.flatten.sort 0 (by simp [flatten, ndim]) descending) :=
  rfl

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

/-- `sort` as in NumPy. Panics for an axis out of range. -/
def sort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) : NDArray α :=
  getOrPanic (a.sort? axis descending) "sort: axis out of range"

/-- `argsort` as in NumPy. Panics for an axis out of range. -/
def argsort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) :
    NDArray Nat :=
  getOrPanic (a.argsort? axis descending) "argsort: axis out of range"

end NDArray

end Numeric
