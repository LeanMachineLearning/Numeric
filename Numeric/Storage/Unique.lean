/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.Storage.Sort

/-!
# Unique values of lists and buffers

The kernels of `NDArray.uniqueValuesBy`, `uniqueIndicesBy`, `uniqueCountsBy` and `uniqueInverseBy`.
The unique values of a list are computed as NumPy computes them when it sorts: the entries, with
their positions, are sorted stably (`sortedEntries`), then split into maximal runs of consecutive
entries equal for `==` (`runs`). Each run gives a unique value (its first entry), the position of
its first occurrence (the first position of the run, since the sort is stable), and its number of
occurrences (the length of the run). The inverse index of a position is the number of its run.
These lists (`uniqueValuesList`, …) are the specifications; the kernel evaluates them, since
`sortedEntries` sorts with `List.mergeSortFuel`.

`Storage.uniqueBuf` and `Storage.uniqueValuesBuf` compute them on buffers. Their properties are in
`Numeric.Properties.Storage.Unique`.
-/

public section

universe u v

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

/-- The entries of `l` with their positions, sorted stably for `le` by `List.mergeSort`
(`sortedEntries_eq`), written with `List.mergeSortFuel`, which the kernel evaluates. -/
@[expose] def sortedEntries (le : α → α → Bool) (l : List α) : List (α × Nat) :=
  l.zipIdx.mergeSortFuel (fun p q => le p.1 q.1) l.length

theorem sortedEntries_eq (le : α → α → Bool) (l : List α) :
    sortedEntries le l = l.zipIdx.mergeSort fun p q => le p.1 q.1 := by
  rw [sortedEntries, List.mergeSortFuel_eq_mergeSort _ _ _ (by simp)]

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
`argsortList` of the positions after the sort (written `argsortListFuel`, which the kernel
evaluates). -/
@[expose] def inverseOfRuns (se : List (α × Nat)) (rs : List ((α × Nat) × List (α × Nat))) : List Nat :=
  let numbers := (runNumbers rs).toArray
  (argsortListFuel (fun a b => decide (a ≤ b)) (se.map (·.2))).map fun p => numbers[p]?.getD 0

/-- The number of the unique value of each entry of `l` (`mem_runs_uniqueInverse`). -/
@[expose] def uniqueInverseList [BEq α] (le : α → α → Bool) (l : List α) : List Nat :=
  inverseOfRuns (sortedEntries le l) (uniqueRuns le l)

section Sorted

variable (le : α → α → Bool) (l : List α)

@[simp] theorem length_sortedEntries : (sortedEntries le l).length = l.length := by
  simp [sortedEntries_eq]

end Sorted

variable [BEq α] (le : α → α → Bool) (l : List α)

@[simp] theorem flatMap_uniqueRuns : (uniqueRuns le l).flatMap runList = sortedEntries le l :=
  flatMap_runs _ _

@[simp] theorem length_uniqueInverse : (uniqueInverseList le l).length = l.length := by
  simp [uniqueInverseList, inverseOfRuns, argsortListFuel_eq]

end Unique

/-! ### Unique values of a buffer

`Storage.uniqueBuf` computes the four results of `unique_all` from a stable argsort of the
entries (`Storage.argsortLanes`), walking the sorted entries from the last one to the first as
`runs` does (a `foldr`), with the runs stored last run first; a final pass puts them in order. -/

namespace Storage

variable {α : Type u} [Storage α]

/-- Replaces the entry at position `i`, if there is one. -/
@[inline] def setD (b : Buf α) (i : Nat) (x : α) : Buf α :=
  if h : i < size b then set b i x h else b

/-- The state of the walk of `uniqueBuf`: the runs found so far, last run first (their first
entries, the positions of these entries, and their lengths), and for each position of the array
processed so far, the number of its run counted from the last run. -/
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

/-- The results of `unique_all` on a buffer of `n` entries: the unique values, the positions of
their first occurrences, the number of the unique value of each entry, and their numbers of
occurrences. -/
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

/-- The four results of `unique_all` for the stable sort by `le` (`uniqueValuesList`, …). With
`lawful`, for a total preorder, the sort skips the merges of runs already in order. -/
@[specialize] def uniqueBuf (le : α → α → Bool) (lawful : Bool) (b : Buf α) : UniqueBuf α (size b) :=
  if h : size b = 0 then ⟨empty 0, #[], #[], #[], by simp [h]⟩
  else
    let n := size b
    let x0 := get b 0 (by lia)
    let perm : Array Nat := argsortLanes le lawful 1 n 1 b (by simp [n])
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

/-- The walk of `uniqueValuesBuf` over the sorted buffer `s`, from its last position. -/
@[inline] def walkVals (s : Buf α) (x0 : α) : ValState α :=
  ufold (size s) (fun j _ st => valStep s x0 (size s - 1 - j) st) ⟨empty (size s), #[]⟩

/-- The unique values and their numbers of occurrences, for the stable sort by `le`
(`uniqueValuesList`, `uniqueCountsList`): the entries are sorted (`sortLanes`), then split into
runs. Unlike `uniqueBuf`, the positions of the entries are not needed. With `lawful`, for a total
preorder, the sort skips the merges of runs already in order. -/
@[specialize] def uniqueValuesBuf (le : α → α → Bool) (lawful : Bool) (b : Buf α) :
    Buf α × Array Nat :=
  if h : size b = 0 then (empty 0, #[])
  else
    let x0 := get b 0 (by lia)
    let st := walkVals (sortLanes le lawful 1 (size b) 1 b (by simp)) x0
    let r := st.cnts.size
    (ofFn r fun j => getD st.vals (r - 1 - j) x0,
      Array.ofFn fun j : Fin r => st.cnts[r - 1 - j]?.getD 0)

end Storage

end Numeric
