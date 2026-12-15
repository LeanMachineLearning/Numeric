/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search
public import Numeric.Spec.NDArray.Search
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

The specifications, for `l` the entries of the array in row-major order:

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
-/

public section

universe u v

open Numeric.Shape

namespace Numeric

/-! ### Runs -/

section Runs

variable {β : Type v} (r : β → β → Bool)

/-- Splits `l` into its maximal runs of consecutive entries, each related by `r` to the next. A run is
given by its first entry and the list of the others (`runList`). -/
@[expose] def runs (l : List β) : List (β × List β) :=
  l.foldr (fun x acc => match acc with
    | (y, g) :: gs => if r x y then (x, y :: g) :: gs else (x, []) :: acc
    | [] => [(x, [])]) []

/-- The entries of a run. -/
@[expose] def runList (p : β × List β) : List β := p.1 :: p.2

@[simp] theorem runs_nil : runs r [] = [] := by rfl

variable {r}

theorem runs_cons_of_nil {x : β} {xs : List β} (h : runs r xs = []) :
    runs r (x :: xs) = [(x, [])] := by
  simp only [runs, List.foldr_cons]
  simp only [runs] at h
  rw [h]

theorem runs_cons_of_rel {x y : β} {xs g : List β} {gs : List (β × List β)}
    (h : runs r xs = (y, g) :: gs) (hxy : r x y) : runs r (x :: xs) = (x, y :: g) :: gs := by
  simp only [runs, List.foldr_cons]
  simp only [runs] at h
  rw [h]
  simp [hxy]

theorem runs_cons_of_not_rel {x y : β} {xs g : List β} {gs : List (β × List β)}
    (h : runs r xs = (y, g) :: gs) (hxy : r x y = false) :
    runs r (x :: xs) = (x, []) :: (y, g) :: gs := by
  simp only [runs, List.foldr_cons]
  simp only [runs] at h
  rw [h]
  simp [hxy]

variable (r)

/-- The runs split `l`. -/
@[simp] theorem flatMap_runs (l : List β) : (runs r l).flatMap runList = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    match h : runs r xs with
    | [] => rw [runs_cons_of_nil h]; rw [h] at ih; simp_all [runList]
    | (y, g) :: gs =>
      rw [h] at ih
      cases hxy : r x y
      · rw [runs_cons_of_not_rel h hxy]; simp_all [runList]
      · rw [runs_cons_of_rel h hxy]; simp_all [runList]

/-- The last entry of a run. -/
@[expose] def runLast (p : β × List β) : β := p.2.getLast?.getD p.1

/-- The number of the run of each entry of the concatenation of the runs `rs`. -/
@[expose] def runNumbers (rs : List (β × List β)) : List Nat :=
  rs.zipIdx.flatMap fun (p, k) => List.replicate (p.2.length + 1) k

@[simp] theorem runNumbers_nil : runNumbers ([] : List (β × List β)) = [] := by rfl

theorem runNumbers_cons (p : β × List β) (rs : List (β × List β)) :
    runNumbers (p :: rs) = List.replicate (p.2.length + 1) 0 ++ (runNumbers rs).map (· + 1) := by
  simp only [runNumbers, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map]
  congr 1
  rw [List.map_flatMap]
  congr 1
  funext q
  simp [Prod.map, List.map_replicate]

@[simp] theorem length_runNumbers (rs : List (β × List β)) :
    (runNumbers rs).length = (rs.flatMap runList).length := by
  induction rs with
  | nil => rfl
  | cons p rs ih => simp [runNumbers_cons, ih, runList]; lia

end Runs

/-! ### Unique values of a list -/

section Unique

variable {α : Type u}

/-- The entries of `l` with their positions, sorted stably for `le`. -/
@[expose] def sortedEntries (le : α → α → Bool) (l : List α) : List (α × Nat) :=
  l.zipIdx.mergeSort fun p q => le p.1 q.1

/-- The runs of entries of `l` equal for `==`, after a stable sort for `le`. -/
@[expose] def uniqueRuns [BEq α] (le : α → α → Bool) (l : List α) : List ((α × Nat) × List (α × Nat)) :=
  runs (fun p q => p.1 == q.1) (sortedEntries le l)

/-- The unique values of `l`: the first entry of each run. -/
@[expose] def uniqueValuesList [BEq α] (le : α → α → Bool) (l : List α) : List α :=
  (uniqueRuns le l).map (·.1.1)

/-- The position in `l` of the first occurrence of each unique value. -/
@[expose] def uniqueIndicesList [BEq α] (le : α → α → Bool) (l : List α) : List Nat :=
  (uniqueRuns le l).map (·.1.2)

/-- The number of occurrences of each unique value. -/
@[expose] def uniqueCountsList [BEq α] (le : α → α → Bool) (l : List α) : List Nat :=
  (uniqueRuns le l).map (·.2.length + 1)

/-- The number of the run of each entry, from the sorted entries `se` with their positions and their
runs `rs`. The run of entry `i` is found through the position of `i` in the sorted entries, given by
`argsortList` of the positions after the sort. -/
@[expose] def inverseOfRuns (se : List (α × Nat)) (rs : List ((α × Nat) × List (α × Nat))) : List Nat :=
  let numbers := (runNumbers rs).toArray
  (argsortList (fun a b => decide (a ≤ b)) (se.map (·.2))).map fun p => numbers[p]?.getD 0

/-- The number of the unique value of each entry of `l` (`mem_runs_uniqueInverse`). -/
@[expose] def uniqueInverseList [BEq α] (le : α → α → Bool) (l : List α) : List Nat :=
  inverseOfRuns (sortedEntries le l) (uniqueRuns le l)

section Sorted

variable (le : α → α → Bool) (l : List α)

@[simp] theorem length_sortedEntries : (sortedEntries le l).length = l.length := by
  simp [sortedEntries]

end Sorted

variable [BEq α] (le : α → α → Bool) (l : List α)

@[simp] theorem flatMap_uniqueRuns : (uniqueRuns le l).flatMap runList = sortedEntries le l :=
  flatMap_runs _ _

@[simp] theorem length_uniqueInverse : (uniqueInverseList le l).length = l.length := by
  simp [uniqueInverseList, inverseOfRuns]

end Unique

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

/-- The unique values of `a`, sorted for `le`: the 1-dimensional array of `uniqueValuesList`. -/
def uniqueValuesBy : NDArray α := ofList1 (uniqueValuesList le a.toList)

/-- The positions of the first occurrences of the unique values of `a`, in row-major order. -/
def uniqueIndicesBy : NDArray Nat := ofList1 (uniqueIndicesList le a.toList)

/-- The numbers of occurrences of the unique values of `a`. -/
def uniqueCountsBy : NDArray Nat := ofList1 (uniqueCountsList le a.toList)

/-- The number of the unique value of each entry of `a`, with the shape of `a`. -/
def uniqueInverseBy : NDArray Nat :=
  ofArray a.shape (uniqueInverseList le a.toList).toArray (by simp)

/-- `unique_all`, with NumPy's sort order. The entries are sorted once for the four results, which
are those of `uniqueValuesBy`, `uniqueIndicesBy`, `uniqueInverseBy` and `uniqueCountsBy`
(`uniqueAll_values`, …). -/
@[expose] def uniqueAll [SortOrder α] : UniqueAll α :=
  let se := sortedEntries SortOrder.le a.toList
  let rs := runs (fun p q : α × Nat => p.1 == q.1) se
  { values := ofList1 (rs.map (·.1.1))
    indices := ofList1 (rs.map (·.1.2))
    inverseIndices := ofArray a.shape (inverseOfRuns se rs).toArray
      (by simpa [uniqueInverseList, uniqueRuns] using length_uniqueInverse SortOrder.le a.toList)
    counts := ofList1 (rs.map (·.2.length + 1)) }

/-- `unique_values`, with NumPy's sort order. NumPy does not sort them. -/
def uniqueValues [SortOrder α] : NDArray α := a.uniqueValuesBy SortOrder.le

/-- `unique_counts`, with NumPy's sort order: the unique values and their numbers of occurrences,
those of `uniqueValuesBy` and `uniqueCountsBy`. -/
def uniqueCounts [SortOrder α] : NDArray α × NDArray Nat :=
  let u := a.uniqueAll
  (u.values, u.counts)

/-- `unique_inverse`, with NumPy's sort order: the unique values and the number of the unique value
of each entry, those of `uniqueValuesBy` and `uniqueInverseBy`. -/
def uniqueInverse [SortOrder α] : NDArray α × NDArray Nat :=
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

/-- Whether each entry of `x1` is related by `eq` to some entry of `x2`, or, if `invert`, to none. -/
@[specialize] def isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool := false) :
    NDArray Bool :=
  x1.map fun x => Storage.anyFrom x2.buf (eq x ·) 0 != invert

/-- `isin` as in the array API, with `==`: for floats, NaN is in no array, and `0.0` is in an array
containing `-0.0`, as in NumPy. -/
@[specialize] def isin [BEq α] (x1 x2 : NDArray α) (invert : Bool := false) : NDArray Bool :=
  isinBy (· == ·) x1 x2 invert

end NDArray

end Numeric
