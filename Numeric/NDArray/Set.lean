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

/-! ### Unique values of a buffer

`Storage.uniqueBuf` computes the four results of `unique_all` from a stable argsort of the entries
(`Storage.argsortLanes`), walking the sorted entries from the last one to the first as `runs` does (a
`foldr`), with the runs stored last run first; a final pass puts them in order. -/

namespace Storage

variable {α : Type u} [Storage α]

/-- Replaces the entry at position `i`, if there is one. -/
@[inline] def setD (b : Buf α) (i : Nat) (x : α) : Buf α :=
  if h : i < size b then set b i x h else b

/-- The state of the walk of `uniqueBuf`: the runs found so far, last run first (their first entries,
the positions of these entries, and their lengths), and for each position of the array processed so far,
the number of its run counted from the last run. -/
structure RunState (α : Type u) [Storage α] where
  /-- The first entry of each run. -/
  vals : Buf α
  /-- The position of the first entry of each run. -/
  idxs : Array Nat
  /-- The length of each run. -/
  cnts : Array Nat
  /-- The number of the run of each position, counted from the last run. -/
  inv : Array Nat

variable [BEq α]

/-- One step of the walk of `uniqueBuf`, at position `k` of the sorted order `perm`: the entry at
position `perm[k]` of `b` joins the run after it if it is `==` to the next entry in sorted order, or
starts a new run. -/
@[inline] def runStep (b : Buf α) (x0 : α) (perm : Array Nat) (k : Nat) (st : RunState α) :
    RunState α :=
  let ⟨vals, idxs, cnts, inv⟩ := st
  let i := perm[k]?.getD 0
  let x := getD b i x0
  if k + 1 < perm.size && (x == getD b (perm[k + 1]?.getD 0) x0) then
    let t := cnts.size - 1
    let c := cnts[t]?.getD 0
    { vals := setD vals t x, idxs := idxs.setIfInBounds t i, cnts := cnts.setIfInBounds t (c + 1),
      inv := inv.setIfInBounds i t }
  else
    let t := cnts.size
    { vals := push vals x, idxs := idxs.push i, cnts := cnts.push 1, inv := inv.setIfInBounds i t }

theorem size_inv_runStep (b : Buf α) (x0 : α) (perm : Array Nat) (k : Nat) (st : RunState α) :
    (runStep b x0 perm k st).inv.size = st.inv.size := by
  unfold runStep
  dsimp only
  split <;> simp

/-- The walk of `uniqueBuf` over the sorted order `perm`, from its last position to its first. -/
@[inline] def walkRuns (b : Buf α) (x0 : α) (perm : Array Nat) :
    {st : RunState α // st.inv.size = perm.size} :=
  ufold perm.size (fun j _ st =>
      ⟨runStep b x0 perm (perm.size - 1 - j) st.1, by rw [size_inv_runStep, st.2]⟩)
    ⟨⟨empty perm.size, #[], #[], Array.replicate perm.size 0⟩, by simp⟩

/-- The results of `unique_all` on a buffer of `n` entries: the unique values, the positions of their
first occurrences, the number of the unique value of each entry, and their numbers of occurrences. -/
structure UniqueBuf (α : Type u) [Storage α] (n : Nat) where
  /-- The unique values. -/
  values : Buf α
  /-- The position of the first occurrence of each unique value. -/
  indices : Array Nat
  /-- The number of the unique value of each entry. -/
  inverse : Array Nat
  /-- The number of occurrences of each unique value. -/
  counts : Array Nat
  size_inverse : inverse.size = n

/-- The four results of `unique_all` for the stable sort by `le` (`uniqueValuesList`, …). -/
@[specialize] def uniqueBuf (le : α → α → Bool) (b : Buf α) : UniqueBuf α (size b) :=
  if h : size b = 0 then ⟨empty 0, #[], #[], #[], by simp [h]⟩
  else
    let n := size b
    let x0 := get b 0 (by lia)
    let perm : Array Nat := argsortLanes le 1 n 1 b (by simp [n])
    let st := walkRuns b x0 perm
    let r := st.1.cnts.size
    { values := ofFn r fun j => getD st.1.vals (r - 1 - j) x0
      indices := Array.ofFn fun j : Fin r => st.1.idxs[r - 1 - j]?.getD 0
      inverse := st.1.inv.map (r - 1 - ·)
      counts := Array.ofFn fun j : Fin r => st.1.cnts[r - 1 - j]?.getD 0
      size_inverse := by rw [Array.size_map, st.2]; exact size_argsortLanes .. }

/-- The state of the walk of `uniqueValuesBuf`: the runs found so far, last run first (their first
entries and their lengths). -/
structure ValState (α : Type u) [Storage α] where
  /-- The first entry of each run. -/
  vals : Buf α
  /-- The length of each run. -/
  cnts : Array Nat

/-- One step of the walk of `uniqueValuesBuf`, at position `k` of the sorted buffer `s`: the entry
joins the run after it if it is `==` to the next entry, or starts a new run. -/
@[inline] def valStep (s : Buf α) (x0 : α) (k : Nat) (st : ValState α) : ValState α :=
  let ⟨vals, cnts⟩ := st
  let x := getD s k x0
  if k + 1 < size s && (x == getD s (k + 1) x0) then
    let t := cnts.size - 1
    let c := cnts[t]?.getD 0
    { vals := setD vals t x, cnts := cnts.setIfInBounds t (c + 1) }
  else
    { vals := push vals x, cnts := cnts.push 1 }

/-- The walk of `uniqueValuesBuf` over the sorted buffer `s`, from its last position to its first. -/
@[inline] def walkVals (s : Buf α) (x0 : α) : ValState α :=
  ufold (size s) (fun j _ st => valStep s x0 (size s - 1 - j) st) ⟨empty (size s), #[]⟩

/-- The unique values and their numbers of occurrences, for the stable sort by `le`
(`uniqueValuesList`, `uniqueCountsList`): the entries are sorted (`sortLanes`), then split into runs.
Unlike `uniqueBuf`, the positions of the entries are not needed. -/
@[specialize] def uniqueValuesBuf (le : α → α → Bool) (b : Buf α) : Buf α × Array Nat :=
  if h : size b = 0 then (empty 0, #[])
  else
    let x0 := get b 0 (by lia)
    let st := walkVals (sortLanes le 1 (size b) 1 b (by simp)) x0
    let r := st.cnts.size
    (ofFn r fun j => getD st.vals (r - 1 - j) x0,
      Array.ofFn fun j : Fin r => st.cnts[r - 1 - j]?.getD 0)

end Storage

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

/-- The unique values of `a`, sorted for `le`: the 1-dimensional array of `uniqueValuesList`
(`uniqueValuesBy_eq`). -/
@[specialize] def uniqueValuesBy : NDArray α :=
  let u := Storage.uniqueValuesBuf le a.buf
  ⟨[Storage.size u.1], u.1, by simp⟩

/-- The positions of the first occurrences of the unique values of `a`, in row-major order
(`uniqueIndicesBy_eq`). -/
@[specialize] def uniqueIndicesBy : NDArray Nat :=
  let u := Storage.uniqueBuf le a.buf
  ⟨[u.indices.size], u.indices, by simp; rfl⟩

/-- The numbers of occurrences of the unique values of `a` (`uniqueCountsBy_eq`). -/
@[specialize] def uniqueCountsBy : NDArray Nat :=
  let u := Storage.uniqueValuesBuf le a.buf
  ⟨[u.2.size], u.2, by simp; rfl⟩

/-- The number of the unique value of each entry of `a`, with the shape of `a`
(`getElem_uniqueInverseBy`). -/
@[specialize] def uniqueInverseBy : NDArray Nat :=
  let u := Storage.uniqueBuf le a.buf
  ⟨a.shape, u.inverse, by rw [← a.size_buf]; exact u.size_inverse⟩

/-- `unique_all`, with NumPy's sort order. The entries are sorted once for the four results, which
are those of `uniqueValuesBy`, `uniqueIndicesBy`, `uniqueInverseBy` and `uniqueCountsBy`
(`uniqueAll_values`, …). -/
@[expose, specialize] def uniqueAll [SortOrder α] : UniqueAll α :=
  let u := Storage.uniqueBuf SortOrder.le a.buf
  { values := ⟨[Storage.size u.values], u.values, by simp⟩
    indices := ⟨[u.indices.size], u.indices, by simp; rfl⟩
    inverseIndices := ⟨a.shape, u.inverse, by rw [← a.size_buf]; exact u.size_inverse⟩
    counts := ⟨[u.counts.size], u.counts, by simp; rfl⟩ }

/-- `unique_values`, with NumPy's sort order. NumPy does not sort them. -/
@[specialize] def uniqueValues [SortOrder α] : NDArray α := a.uniqueValuesBy SortOrder.le

/-- `unique_counts`, with NumPy's sort order: the unique values and their numbers of occurrences,
those of `uniqueValuesBy` and `uniqueCountsBy` (`uniqueCounts_eq`), computed together. -/
@[specialize] def uniqueCounts [SortOrder α] : NDArray α × NDArray Nat :=
  let u := Storage.uniqueValuesBuf SortOrder.le a.buf
  (⟨[Storage.size u.1], u.1, by simp⟩, ⟨[u.2.size], u.2, by simp; rfl⟩)

/-- `unique_inverse`, with NumPy's sort order: the unique values and the number of the unique value
of each entry, those of `uniqueValuesBy` and `uniqueInverseBy`. -/
@[specialize] def uniqueInverse [SortOrder α] : NDArray α × NDArray Nat :=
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
