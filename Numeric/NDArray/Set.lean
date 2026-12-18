/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search
public import Numeric.Properties.NDArray.Search
public import Numeric.Storage.Unique
public import Numeric.Properties.Storage.Unique
public import Numeric.NDArray.Set.Defs
public import Numeric.NDArray.Set.Impl
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort
import all Numeric.NDArray.Set.Impl

/-!
# Set functions

The array API's `unique_all`, `unique_counts`, `unique_inverse`, `unique_values` and `isin`.

The unique values of an array are computed as NumPy computes them when it sorts: the entries, with
their positions in row-major order, are sorted stably (`sortedEntries`), then split into maximal runs
of consecutive entries equal for `==` (`runs`). Each run gives a unique value (its first entry), the
position of its first occurrence (the first position of the run, since the sort is stable), and its
number of occurrences (the length of the run). The inverse index of a position is the number of its
run.

As in NumPy 2 and the array API (`equal_nan=False`), NaNs are not equal to each other, so each NaN is a
unique value of its own, and `0.0` and `-0.0` are the same unique value, represented by the first of
them in the order of the sort. NumPy's `unique_values` returns its values in an unspecified order
(NumPy 2.3 and later use a hash table for integers); Numeric returns them sorted.

The list-level definitions and kernels are in `Numeric.Storage.Unique`. The specifications, for
`l` the entries of the array in row-major order:

* `flatMap_runs`, `rel_of_mem_runs`, `not_rel_runs` (`not_beq_uniqueRuns`): the runs split the sorted
  entries, consecutive entries of a run are equal for `==`, and the last entry of a run is not equal
  to the first entry of the next one;
* `pairwise_uniqueValues`: the unique values are sorted, for a transitive and total comparison;
* `getElem_uniqueIndices`: the entry of `l` at the position of the first occurrence of a unique value
  is that value;
* `sum_uniqueCounts`: the numbers of occurrences add up to the number of entries;
* `mem_runs_uniqueInverse` (`mem_runs_uniqueInverseBy` for arrays): entry `i` of `l` belongs to the
  run of number `inverse[i]`.

`isin x1 x2` tells, for each entry of `x1`, whether it is `==` to some entry of `x2`
(`getElem_isinBy_false`). Its code sorts `x2` and bisects it, since `==` agrees with NumPy's order
(`LawfulSortBEq`, `any_beq_eq_of_sorted`).

`uniqueValuesBy`, `uniqueIndicesBy`, `uniqueCountsBy`, `uniqueInverseBy`, `uniqueCounts`, `uniqueAll`,
`isinBy` and `isin` are specifications, which the kernel evaluates: the arrays of the lists above,
and `List.any` for `isin`. Their code is in `*Impl` twins, which compute on buffers
(`Numeric.NDArray.Set.Impl`). `uniqueValues` and `uniqueInverse` are compositions of them, exposed
so that the kernel evaluates them too. `UniqueAll` is in `Numeric.NDArray.Set.Defs`.
-/

public section

universe u v

open Numeric.Shape

namespace Numeric

/-! ### Unique values of an array -/

namespace NDArray

variable {α : Type u} [Storage α] [BEq α] (le : α → α → Bool) (a : NDArray α)

/-- The unique values of `a`, sorted for `le`: the 1-dimensional array of `uniqueValuesList` of the
entries in row-major order. This is the specification; the code is `uniqueValuesByImpl`
(`uniqueValuesBy_eq_uniqueValuesByImpl`). -/
@[expose] noncomputable def uniqueValuesBy : NDArray α :=
  ofList1 (uniqueValuesList le a.toList)

theorem uniqueValuesByImpl_eq : a.uniqueValuesByImpl le = ofList1 (uniqueValuesList le a.toList) := by
  have h := (Storage.uniqueValuesBuf_spec le false (by simp) a.buf).1
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueValuesByImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [Storage.size_eq, ← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

/-- The code of `uniqueValuesBy` computes `uniqueValuesBy`. -/
@[csimp] theorem uniqueValuesBy_eq_uniqueValuesByImpl : @uniqueValuesBy = @uniqueValuesByImpl := by
  funext α _ _ le a
  exact (uniqueValuesByImpl_eq le a).symm

/-- The positions of the first occurrences of the unique values of `a`, in row-major order: the
1-dimensional array of `uniqueIndicesList`. This is the specification; the code is
`uniqueIndicesByImpl` (`uniqueIndicesBy_eq_uniqueIndicesByImpl`). -/
@[expose] noncomputable def uniqueIndicesBy : NDArray Nat :=
  ofList1 (uniqueIndicesList le a.toList)

theorem uniqueIndicesByImpl_eq :
    a.uniqueIndicesByImpl le = ofList1 (uniqueIndicesList le a.toList) := by
  have h := (Storage.uniqueBuf_spec le false (by simp) a.buf).2.1
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueIndicesByImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

/-- The code of `uniqueIndicesBy` computes `uniqueIndicesBy`. -/
@[csimp] theorem uniqueIndicesBy_eq_uniqueIndicesByImpl :
    @uniqueIndicesBy = @uniqueIndicesByImpl := by
  funext α _ _ le a
  exact (uniqueIndicesByImpl_eq le a).symm

/-- The numbers of occurrences of the unique values of `a`: the 1-dimensional array of
`uniqueCountsList`. This is the specification; the code is `uniqueCountsByImpl`
(`uniqueCountsBy_eq_uniqueCountsByImpl`). -/
@[expose] noncomputable def uniqueCountsBy : NDArray Nat :=
  ofList1 (uniqueCountsList le a.toList)

theorem uniqueCountsByImpl_eq : a.uniqueCountsByImpl le = ofList1 (uniqueCountsList le a.toList) := by
  have h := (Storage.uniqueValuesBuf_spec le false (by simp) a.buf).2
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueCountsByImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

/-- The code of `uniqueCountsBy` computes `uniqueCountsBy`. -/
@[csimp] theorem uniqueCountsBy_eq_uniqueCountsByImpl : @uniqueCountsBy = @uniqueCountsByImpl := by
  funext α _ _ le a
  exact (uniqueCountsByImpl_eq le a).symm

theorem size_uniqueInverseList_toList :
    (uniqueInverseList le a.toList).toArray.size = a.shape.size := by
  simp [toList]

/-- The number of the unique value of each entry of `a`, with the shape of `a`: the entries of
`uniqueInverseList` in row-major order (`getElem_uniqueInverseBy`). This is the specification; the
code is `uniqueInverseByImpl` (`uniqueInverseBy_eq_uniqueInverseByImpl`). -/
@[expose] noncomputable def uniqueInverseBy : NDArray Nat :=
  ofArray a.shape (uniqueInverseList le a.toList).toArray (size_uniqueInverseList_toList le a)

theorem uniqueInverseByImpl_eq : a.uniqueInverseByImpl le =
    ofArray a.shape (uniqueInverseList le a.toList).toArray (size_uniqueInverseList_toList le a) := by
  have h := (Storage.uniqueBuf_spec le false (by simp) a.buf).2.2.2
  rw [ext_iff']
  refine ⟨rfl, ?_⟩
  rw [toArray_ofArray]
  exact Array.toList_inj.1 h

/-- The code of `uniqueInverseBy` computes `uniqueInverseBy`. -/
@[csimp] theorem uniqueInverseBy_eq_uniqueInverseByImpl :
    @uniqueInverseBy = @uniqueInverseByImpl := by
  funext α _ _ le a
  exact (uniqueInverseByImpl_eq le a).symm

/-- `unique_all`, with NumPy's sort order: the results of `uniqueValuesBy`, `uniqueIndicesBy`,
`uniqueInverseBy` and `uniqueCountsBy`. This is the specification; the code is `uniqueAllImpl`,
which sorts the entries once for the four results (`uniqueAll_eq_uniqueAllImpl`). -/
@[expose] noncomputable def uniqueAll [SortOrder α] : UniqueAll α :=
  { values := a.uniqueValuesBy SortOrder.le
    indices := a.uniqueIndicesBy SortOrder.le
    inverseIndices := a.uniqueInverseBy SortOrder.le
    counts := a.uniqueCountsBy SortOrder.le }

/-- The code of `uniqueAll` computes `uniqueAll`. -/
@[csimp] theorem uniqueAll_eq_uniqueAllImpl : @uniqueAll = @uniqueAllImpl := by
  funext α _ _ a _
  have hv : (a.uniqueAllImpl).values = ofList1 (uniqueValuesList SortOrder.le a.toList) := by
    have h := (Storage.uniqueBuf_spec SortOrder.le true (fun _ => SortOrder.isTotalPreorder_le) a.buf).1
    rw [ext_iff']
    refine ⟨?_, ?_⟩
    · simp only [uniqueAllImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
      rw [Storage.size_eq, ← Array.length_toList, h]; rfl
    · simp only [ofList1, ofArray1, toArray_ofArray]
      exact Array.toList_inj.1 h
  have hc : (a.uniqueAllImpl).counts = ofList1 (uniqueCountsList SortOrder.le a.toList) := by
    have h := (Storage.uniqueBuf_spec SortOrder.le true (fun _ => SortOrder.isTotalPreorder_le) a.buf).2.2.1
    rw [ext_iff']
    refine ⟨?_, ?_⟩
    · simp only [uniqueAllImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
      rw [← Array.length_toList, h]; rfl
    · simp only [ofList1, ofArray1, toArray_ofArray]
      exact Array.toList_inj.1 h
  have hi : (a.uniqueAllImpl).indices = ofList1 (uniqueIndicesList SortOrder.le a.toList) := by
    have h := (Storage.uniqueBuf_spec SortOrder.le true (fun _ => SortOrder.isTotalPreorder_le)
      a.buf).2.1
    rw [ext_iff']
    refine ⟨?_, ?_⟩
    · simp only [uniqueAllImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
      rw [← Array.length_toList, h]; rfl
    · simp only [ofList1, ofArray1, toArray_ofArray]
      exact Array.toList_inj.1 h
  have hinv : (a.uniqueAllImpl).inverseIndices = ofArray a.shape
      (uniqueInverseList SortOrder.le a.toList).toArray
      (size_uniqueInverseList_toList SortOrder.le a) := by
    have h := (Storage.uniqueBuf_spec SortOrder.le true (fun _ => SortOrder.isTotalPreorder_le)
      a.buf).2.2.2
    rw [ext_iff']
    refine ⟨rfl, ?_⟩
    rw [toArray_ofArray]
    exact Array.toList_inj.1 h
  rcases hu : a.uniqueAllImpl with ⟨v, i, inv, c⟩
  rw [hu] at hv hc hi hinv
  simp only at hv hc hi hinv
  simp only [uniqueAll, uniqueValuesBy, uniqueIndicesBy, uniqueCountsBy, uniqueInverseBy, hv, hc, hi,
    hinv]

/-- `unique_values`, with NumPy's sort order. NumPy does not sort them. -/
@[expose, specialize] def uniqueValues [SortOrder α] : NDArray α := a.uniqueValuesBy SortOrder.le

/-- `unique_counts`, with NumPy's sort order: the unique values and their numbers of occurrences,
those of `uniqueValuesBy` and `uniqueCountsBy`. This is the specification; the code is
`uniqueCountsImpl`, which computes them together (`uniqueCounts_eq_uniqueCountsImpl`). -/
@[expose] noncomputable def uniqueCounts [SortOrder α] : NDArray α × NDArray Nat :=
  (a.uniqueValuesBy SortOrder.le, a.uniqueCountsBy SortOrder.le)

/-- The code of `uniqueCounts` computes `uniqueCounts`. -/
@[csimp] theorem uniqueCounts_eq_uniqueCountsImpl : @uniqueCounts = @uniqueCountsImpl := by
  funext α _ _ a _
  have h := Storage.uniqueValuesBuf_spec SortOrder.le true (fun _ => SortOrder.isTotalPreorder_le)
    a.buf
  rw [uniqueCounts, uniqueValuesBy_eq_uniqueValuesByImpl, uniqueCountsBy_eq_uniqueCountsByImpl,
    uniqueValuesByImpl_eq, uniqueCountsByImpl_eq]
  simp only [uniqueCountsImpl, Prod.mk.injEq]
  constructor
  · rw [ext_iff']
    refine ⟨?_, ?_⟩
    · simp only [ofList1, ofArray1, shape_ofArray, List.size_toArray]
      rw [Storage.size_eq, ← Array.length_toList, h.1]; rfl
    · simp only [ofList1, ofArray1, toArray_ofArray]
      exact (Array.toList_inj.1 h.1).symm
  · rw [ext_iff']
    refine ⟨?_, ?_⟩
    · simp only [ofList1, ofArray1, shape_ofArray, List.size_toArray]
      rw [← Array.length_toList, h.2]; rfl
    · simp only [ofList1, ofArray1, toArray_ofArray]
      exact (Array.toList_inj.1 h.2).symm

/-- `unique_inverse`, with NumPy's sort order: the unique values and the number of the unique value
of each entry, those of `uniqueValuesBy` and `uniqueInverseBy`. -/
@[expose, specialize] def uniqueInverse [SortOrder α] : NDArray α × NDArray Nat :=
  let u := a.uniqueAll
  (u.values, u.inverseIndices)

end NDArray

/-! ### `isin` -/

namespace NDArray

variable {α : Type u} [Storage α]

/-- `anyFrom` tests the entries of the buffer from position `i` on. -/
theorem anyFrom_eq (b : Storage.Buf α) (f : α → Bool) (i : Nat) :
    Storage.anyFrom b f i = ((Storage.toArray b).toList.drop i).any f := by
  fun_induction Storage.anyFrom b f i with
  | case1 i h ih =>
    have h' : i < (Storage.toArray b).toList.length := by simpa [← Storage.size_eq] using h
    rw [ih, List.drop_eq_getElem_cons h', List.any_cons]
    simp
  | case2 i h =>
    rw [List.drop_eq_nil_of_le (by simp [← Storage.size_eq]; lia)]
    rfl

/-- Whether each entry of `x1` is related by `eq` to some entry of `x2`, or, if `invert`, to none.
This is the specification; the code is `isinByImpl`, which reads the buffer of `x2` in place
(`isinBy_eq_isinByImpl`). -/
@[expose] noncomputable def isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool := false) :
    NDArray Bool :=
  x1.map fun x => x2.toList.any (eq x ·) != invert

/-- The code of `isinBy` computes `isinBy`. -/
@[csimp] theorem isinBy_eq_isinByImpl : @isinBy = @isinByImpl := by
  funext α _ eq x1 x2 invert
  simp only [isinBy, isinByImpl, anyFrom_eq, List.drop_zero]
  rfl

/-- `isin` as in the array API, with `==`: for floats, NaN is in no array, and `0.0` is in an array
containing `-0.0`, as in NumPy. This is the specification; the code is `isinImpl`, which sorts `x2`
and bisects it, since `==` agrees with NumPy's order (`isin_eq_isinImpl`). -/
@[expose] noncomputable def isin [BEq α] [SortOrder α] [LawfulSortBEq α] (x1 x2 : NDArray α)
    (invert : Bool := false) : NDArray Bool :=
  isinBy (· == ·) x1 x2 invert

omit [Storage α] in
/-- In a list sorted for NumPy's order, an entry `x` is `==` to some entry exactly when it is `==` to
the entry at the first position `p` whose entry is not below `x`. -/
theorem any_beq_eq_of_sorted [BEq α] [SortOrder α] [LawfulSortBEq α] (xs : Array α)
    (hs : xs.toList.Pairwise fun a b => SortOrder.le a b) (x : α) (p : Nat) (hp : p ≤ xs.size)
    (h1 : ∀ k (hk : k < xs.size), k < p → SortOrder.le x xs[k] = false)
    (h2 : ∀ k (hk : k < xs.size), p ≤ k → SortOrder.le x xs[k] = true) :
    xs.toList.any (x == ·) = if h : p < xs.size then x == xs[p] else false := by
  have hlaw := (SortOrder.isTotalPreorder_le (α := α))
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    simp only [Array.length_toList] at hk
    simp only [Array.getElem_toList] at hxy
    rw [LawfulSortBEq.beq_eq] at hxy
    simp only [Bool.and_eq_true] at hxy
    obtain ⟨⟨hxk, hkx⟩, hxx⟩ := hxy
    have hpk : p ≤ k := by
      rcases Nat.lt_or_ge k p with hkp | hkp
      · have := h1 k hk hkp
        rw [hxk] at this; cases this
      · exact hkp
    have hpn : p < xs.size := by lia
    simp only [hpn, ↓reduceDIte]
    rw [LawfulSortBEq.beq_eq]
    have hpx : SortOrder.le xs[p] x = true := by
      rcases Nat.lt_or_eq_of_le hpk with hlt | heq
      · have := List.pairwise_iff_getElem.1 hs p k (by simpa using hpn) (by simpa using hk) hlt
        simp only [Array.getElem_toList] at this
        exact hlaw.1 _ _ _ this hkx
      · subst heq; exact hkx
    simp [h2 p hpn (Nat.le_refl _), hpx, hxx]
  · intro h
    split at h
    · rename_i hpn
      exact ⟨xs[p], by simp, h⟩
    · cases h

/-- The code of `isin` computes `isin`. -/
@[csimp] theorem isin_eq_isinImpl : @isin = @isinImpl := by
  funext α _ _ _ _ x1 x2 invert
  simp only [isin, isinImpl]
  split
  · rw [isinBy_eq_isinByImpl]; rfl
  simp only [isinBy]
  congr 1
  funext x
  congr 1
  have hlaw := (SortOrder.isTotalPreorder_le (α := α))
  have hb1 : Storage.size x2.buf = 1 * Storage.size x2.buf * 1 := by simp
  let s := Storage.sortLanes SortOrder.le true 1 (Storage.size x2.buf) 1 x2.buf hb1
  have hsl : (Storage.toArray s).toList = x2.toList.mergeSort SortOrder.le := by
    have := Storage.laneA_sortLanes SortOrder.le true (fun _ => hlaw) 1 (Storage.size x2.buf) 1
      x2.buf hb1 (q := 0) (r := 0) (by lia) (by lia)
    rw [Storage.laneA_flat _ (by rw [← Storage.size_eq, Storage.size_sortLanes]),
      Storage.laneA_flat _ (Storage.size_eq _).symm] at this
    exact this
  have hsize : (Storage.toArray s).size = Storage.size x2.buf := by
    rw [← Storage.size_eq, Storage.size_sortLanes]
  have hsorted : (Storage.toArray s).toList.Pairwise fun a b => SortOrder.le a b := by
    rw [hsl]; exact List.pairwise_mergeSort hlaw.1 hlaw.2 _
  have hperm : x2.toList.any (x == ·) = (Storage.toArray s).toList.any (x == ·) := by
    rw [hsl]
    exact Bool.eq_iff_iff.2 (by simp only [List.any_eq_true, List.mem_mergeSort])
  rw [hperm]
  change _ = ((if h : Storage.bisectBuf s _ 0 _ _ < Storage.size s then
    x == Storage.get s _ h else false))
  rw [bisectBuf_eq]
  have hq := isPrefixPred_of_sorted (xs := Storage.toArray s) hlaw.1 hsorted x false
  simp only [Bool.false_eq_true, ↓reduceIte] at hq
  obtain ⟨-, hb2, hb3, hb4⟩ := bisect_spec hq 0 (Storage.size x2.buf) (by rw [hsize]; exact Nat.le_refl _)
    (Nat.zero_le _)
  rw [any_beq_eq_of_sorted (Storage.toArray s) hsorted x _ (by rw [hsize]; exact hb2)
    (fun k hk hkp => by simpa using hb3 k hk (Nat.zero_le _) hkp)
    (fun k hk hpk => by simpa using hb4 k hk hpk (by rwa [hsize] at hk))]
  simp only [hsize, Storage.size_eq, Storage.get_eq']

end NDArray

end Numeric
