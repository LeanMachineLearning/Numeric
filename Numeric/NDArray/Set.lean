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
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort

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
(`getElem_isinBy_false`).

`uniqueValuesBy`, `uniqueIndicesBy`, `uniqueCountsBy`, `uniqueInverseBy`, `uniqueCounts`, `uniqueAll`
and `isinBy` are specifications, which the kernel evaluates: the arrays of the lists above, and
`List.any` for `isin`. Their code is in `*Impl` twins, which compute on buffers. `uniqueValues`,
`uniqueInverse` and `isin` are compositions of them, exposed so that the kernel evaluates them too.
-/

public section

universe u v

open Numeric.Shape

namespace Numeric

/-! ### Unique values of an array -/

/-- The results of `unique_all`. -/
structure UniqueAll (α : Type u) [Storage α] where
  /-- The unique values, sorted. -/
  values : NDArray α
  /-- The position, in row-major order, of the first occurrence of each unique value. -/
  indices : NDArray Nat
  /-- The number of the unique value of each entry, with the shape of the array. -/
  inverseIndices : NDArray Nat
  /-- The number of occurrences of each unique value. -/
  counts : NDArray Nat

namespace NDArray

variable {α : Type u} [Storage α] [BEq α] (le : α → α → Bool) (a : NDArray α)

/-- The unique values of `a`, sorted for `le`: the 1-dimensional array of `uniqueValuesList` of the
entries in row-major order. This is the specification; the code is `uniqueValuesByImpl`
(`uniqueValuesBy_eq_uniqueValuesByImpl`). -/
@[expose] noncomputable def uniqueValuesBy : NDArray α :=
  ofList1 (uniqueValuesList le a.toList)

/-- `uniqueValuesBy` on buffers: `Storage.uniqueValuesBuf` sorts the entries and splits them into
runs. -/
@[specialize] def uniqueValuesByImpl : NDArray α :=
  let u := Storage.uniqueValuesBuf le a.buf
  ⟨[Storage.size u.1], u.1, by simp⟩

theorem uniqueValuesByImpl_eq : a.uniqueValuesByImpl le = ofList1 (uniqueValuesList le a.toList) := by
  have h := (Storage.uniqueValuesBuf_spec le a.buf).1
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

/-- `uniqueIndicesBy` on buffers, with `Storage.uniqueBuf`. -/
@[specialize] def uniqueIndicesByImpl : NDArray Nat :=
  let u := Storage.uniqueBuf le a.buf
  ⟨[u.indices.size], u.indices, by simp; rfl⟩

theorem uniqueIndicesByImpl_eq :
    a.uniqueIndicesByImpl le = ofList1 (uniqueIndicesList le a.toList) := by
  have h := (Storage.uniqueBuf_spec le a.buf).2.1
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

/-- `uniqueCountsBy` on buffers, with `Storage.uniqueValuesBuf`. -/
@[specialize] def uniqueCountsByImpl : NDArray Nat :=
  let u := Storage.uniqueValuesBuf le a.buf
  ⟨[u.2.size], u.2, by simp; rfl⟩

theorem uniqueCountsByImpl_eq : a.uniqueCountsByImpl le = ofList1 (uniqueCountsList le a.toList) := by
  have h := (Storage.uniqueValuesBuf_spec le a.buf).2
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

/-- `uniqueInverseBy` on buffers, with `Storage.uniqueBuf`. -/
@[specialize] def uniqueInverseByImpl : NDArray Nat :=
  let u := Storage.uniqueBuf le a.buf
  ⟨a.shape, u.inverse, by rw [← a.size_buf]; exact u.size_inverse⟩

theorem uniqueInverseByImpl_eq : a.uniqueInverseByImpl le =
    ofArray a.shape (uniqueInverseList le a.toList).toArray (size_uniqueInverseList_toList le a) := by
  have h := (Storage.uniqueBuf_spec le a.buf).2.2.2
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

/-- `uniqueAll` on buffers: one call of `Storage.uniqueBuf` gives the four results. -/
@[specialize] def uniqueAllImpl [SortOrder α] : UniqueAll α :=
  let u := Storage.uniqueBuf SortOrder.le a.buf
  { values := ⟨[Storage.size u.values], u.values, by simp⟩
    indices := ⟨[u.indices.size], u.indices, by simp; rfl⟩
    inverseIndices := ⟨a.shape, u.inverse, by rw [← a.size_buf]; exact u.size_inverse⟩
    counts := ⟨[u.counts.size], u.counts, by simp; rfl⟩ }

/-- The code of `uniqueAll` computes `uniqueAll`. -/
@[csimp] theorem uniqueAll_eq_uniqueAllImpl : @uniqueAll = @uniqueAllImpl := by
  funext α _ _ a _
  have hv : (a.uniqueAllImpl).values = ofList1 (uniqueValuesList SortOrder.le a.toList) := by
    have h := (Storage.uniqueBuf_spec SortOrder.le a.buf).1
    rw [ext_iff']
    refine ⟨?_, ?_⟩
    · simp only [uniqueAllImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
      rw [Storage.size_eq, ← Array.length_toList, h]; rfl
    · simp only [ofList1, ofArray1, toArray_ofArray]
      exact Array.toList_inj.1 h
  have hc : (a.uniqueAllImpl).counts = ofList1 (uniqueCountsList SortOrder.le a.toList) := by
    have h := (Storage.uniqueBuf_spec SortOrder.le a.buf).2.2.1
    rw [ext_iff']
    refine ⟨?_, ?_⟩
    · simp only [uniqueAllImpl, ofList1, ofArray1, shape_ofArray, List.size_toArray]
      rw [← Array.length_toList, h]; rfl
    · simp only [ofList1, ofArray1, toArray_ofArray]
      exact Array.toList_inj.1 h
  have hi : (a.uniqueAllImpl).indices = a.uniqueIndicesByImpl SortOrder.le := by rfl
  have hinv : (a.uniqueAllImpl).inverseIndices = a.uniqueInverseByImpl SortOrder.le := by rfl
  rcases hu : a.uniqueAllImpl with ⟨v, i, inv, c⟩
  rw [hu] at hv hc hi hinv
  simp only at hv hc hi hinv
  simp only [uniqueAll, uniqueValuesBy, uniqueIndicesBy, uniqueCountsBy, hv, hc, hi, hinv,
    uniqueIndicesByImpl_eq, uniqueInverseBy_eq_uniqueInverseByImpl]

/-- `unique_values`, with NumPy's sort order. NumPy does not sort them. -/
@[expose, specialize] def uniqueValues [SortOrder α] : NDArray α := a.uniqueValuesBy SortOrder.le

/-- `unique_counts`, with NumPy's sort order: the unique values and their numbers of occurrences,
those of `uniqueValuesBy` and `uniqueCountsBy`. This is the specification; the code is
`uniqueCountsImpl`, which computes them together (`uniqueCounts_eq_uniqueCountsImpl`). -/
@[expose] noncomputable def uniqueCounts [SortOrder α] : NDArray α × NDArray Nat :=
  (a.uniqueValuesBy SortOrder.le, a.uniqueCountsBy SortOrder.le)

/-- `uniqueCounts` on buffers: one call of `Storage.uniqueValuesBuf` gives both results. -/
@[specialize] def uniqueCountsImpl [SortOrder α] : NDArray α × NDArray Nat :=
  let u := Storage.uniqueValuesBuf SortOrder.le a.buf
  (⟨[Storage.size u.1], u.1, by simp⟩, ⟨[u.2.size], u.2, by simp; rfl⟩)

/-- The code of `uniqueCounts` computes `uniqueCounts`. -/
@[csimp] theorem uniqueCounts_eq_uniqueCountsImpl : @uniqueCounts = @uniqueCountsImpl := by
  funext α _ _ a _
  have h : a.uniqueCountsImpl =
      (a.uniqueValuesByImpl SortOrder.le, a.uniqueCountsByImpl SortOrder.le) := by rfl
  rw [h, uniqueCounts, uniqueValuesBy_eq_uniqueValuesByImpl, uniqueCountsBy_eq_uniqueCountsByImpl]

/-- `unique_inverse`, with NumPy's sort order: the unique values and the number of the unique value
of each entry, those of `uniqueValuesBy` and `uniqueInverseBy`. -/
@[expose, specialize] def uniqueInverse [SortOrder α] : NDArray α × NDArray Nat :=
  let u := a.uniqueAll
  (u.values, u.inverseIndices)

end NDArray

/-! ### `isin` -/

namespace Storage

variable {α : Type u} [Storage α]

/-- Whether `f` holds for some entry of `b` at a position from `i` on, read in place. -/
@[specialize] def anyFrom (b : Buf α) (f : α → Bool) (i : Nat) : Bool :=
  if h : i < size b then f (get b i h) || anyFrom b f (i + 1) else false
termination_by size b - i

end Storage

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

/-- `isinBy`, reading the buffer of `x2` in place. -/
@[specialize] def isinByImpl (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool := false) :
    NDArray Bool :=
  x1.map fun x => Storage.anyFrom x2.buf (eq x ·) 0 != invert

/-- The code of `isinBy` computes `isinBy`. -/
@[csimp] theorem isinBy_eq_isinByImpl : @isinBy = @isinByImpl := by
  funext α _ eq x1 x2 invert
  simp only [isinBy, isinByImpl, anyFrom_eq, List.drop_zero]
  rfl

/-- `isin` as in the array API, with `==`: for floats, NaN is in no array, and `0.0` is in an array
containing `-0.0`, as in NumPy. -/
@[expose, specialize] def isin [BEq α] (x1 x2 : NDArray α) (invert : Bool := false) : NDArray Bool :=
  isinBy (· == ·) x1 x2 invert

end NDArray

end Numeric
