/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search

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

@[expose] public section

universe u v

open Numeric.Shape

namespace Numeric

/-! ### Runs -/

section Runs

variable {β : Type v} (r : β → β → Bool)

/-- Splits `l` into its maximal runs of consecutive entries, each related by `r` to the next. A run is
given by its first entry and the list of the others (`runList`). -/
def runs (l : List β) : List (β × List β) :=
  l.foldr (fun x acc => match acc with
    | (y, g) :: gs => if r x y then (x, y :: g) :: gs else (x, []) :: acc
    | [] => [(x, [])]) []

/-- The entries of a run. -/
def runList (p : β × List β) : List β := p.1 :: p.2

@[simp] theorem runs_nil : runs r [] = [] := rfl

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

/-- Consecutive entries of a run are related by `r`. -/
theorem rel_of_mem_runs {l : List β} {p : β × List β} (hp : p ∈ runs r l) (k : Nat)
    (hk : k + 1 < (runList p).length) : r (runList p)[k] (runList p)[k + 1] := by
  induction l generalizing p k with
  | nil => simp at hp
  | cons x xs ih =>
    match h : runs r xs with
    | [] =>
      rw [runs_cons_of_nil h] at hp
      simp only [List.mem_singleton] at hp
      subst hp; simp [runList] at hk
    | (y, g) :: gs =>
      cases hxy : r x y
      · rw [runs_cons_of_not_rel h hxy] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simp [runList] at hk
        · exact ih (by rw [h]; exact hp) k hk
      · rw [runs_cons_of_rel h hxy] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · cases k with
          | zero => simpa [runList] using hxy
          | succ k =>
            have := ih (p := (y, g)) (by rw [h]; exact List.mem_cons_self) k
              (by simpa [runList] using hk)
            simpa [runList] using this
        · exact ih (by rw [h]; exact List.mem_cons_of_mem _ hp) k hk

/-- The first entries of the runs form a sublist of `l`. -/
theorem heads_runs_sublist (l : List β) : ((runs r l).map (·.1)).Sublist l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    match h : runs r xs with
    | [] => rw [runs_cons_of_nil h]; simp
    | (y, g) :: gs =>
      rw [h] at ih
      cases hxy : r x y
      · rw [runs_cons_of_not_rel h hxy]
        simpa using ih.cons_cons x
      · rw [runs_cons_of_rel h hxy]
        simpa using (List.sublist_of_cons_sublist ih).cons_cons x

/-- The last entry of a run. -/
def runLast (p : β × List β) : β := p.2.getLast?.getD p.1

/-- The last entry of a run is not related by `r` to the first entry of the next run: the runs are
maximal. -/
theorem not_rel_runs (l : List β) (k : Nat) (hk : k + 1 < (runs r l).length) :
    r (runLast (runs r l)[k]) (runs r l)[k + 1].1 = false := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    match h : runs r xs with
    | [] => rw [runs_cons_of_nil h] at hk; simp at hk
    | (y, g) :: gs =>
      cases hxy : r x y
      · have e := runs_cons_of_not_rel h hxy
        have hk' : k + 1 < ((x, []) :: (y, g) :: gs).length := by simpa [e] using hk
        simp only [e]
        cases k with
        | zero => simpa [runLast] using hxy
        | succ k =>
          have := ih k (by rw [h]; simpa using hk')
          simp only [h] at this
          simpa using this
      · have e := runs_cons_of_rel h hxy
        have hk' : k + 1 < ((x, y :: g) :: gs).length := by simpa [e] using hk
        have := ih k (by rw [h]; simpa using hk')
        simp only [h] at this
        simp only [e]
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this ⊢
          simpa [runLast, List.getLast?_cons] using this
        | succ k => simpa using this

/-- The number of the run of each entry of the concatenation of the runs `rs`. -/
def runNumbers (rs : List (β × List β)) : List Nat :=
  rs.zipIdx.flatMap fun (p, k) => List.replicate (p.2.length + 1) k

@[simp] theorem runNumbers_nil : runNumbers ([] : List (β × List β)) = [] := rfl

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

theorem runNumbers_lt (rs : List (β × List β)) (q : Nat) (hq : q < (runNumbers rs).length) :
    (runNumbers rs)[q] < rs.length := by
  induction rs generalizing q with
  | nil => simp at hq
  | cons p rs ih =>
    simp only [runNumbers_cons, List.getElem_append, List.length_replicate, List.getElem_replicate,
      List.getElem_map, List.length_cons]
    split
    · lia
    · rename_i h
      have hq' : q - (p.2.length + 1) < (runNumbers rs).length := by
        simp only [runNumbers_cons, List.length_append, List.length_replicate, List.length_map] at hq
        lia
      have := ih (q - (p.2.length + 1)) hq'
      lia

/-- Entry `q` of the concatenation of the runs belongs to the run of number `(runNumbers rs)[q]`. -/
theorem getElem_flatMap_mem (rs : List (β × List β)) (q : Nat) (hq : q < (rs.flatMap runList).length) :
    (rs.flatMap runList)[q] ∈
      runList (rs[(runNumbers rs)[q]'(by simpa using hq)]'(runNumbers_lt rs q (by simpa using hq))) := by
  induction rs generalizing q with
  | nil => simp at hq
  | cons p rs ih =>
    simp only [List.flatMap_cons]
    by_cases h : q < (runList p).length
    · have e : (runNumbers (p :: rs))[q]'(by simpa using hq) = 0 := by
        simp only [runList, List.length_cons] at h
        simp [runNumbers_cons, h]
      simp only [e, List.getElem_cons_zero, List.getElem_append_left h]
      exact List.getElem_mem h
    · have hq' : q - (runList p).length < (rs.flatMap runList).length := by
        simp only [List.flatMap_cons, List.length_append] at hq; lia
      have e : (runNumbers (p :: rs))[q]'(by simpa using hq) =
          (runNumbers rs)[q - (runList p).length]'(by simpa using hq') + 1 := by
        simp only [runList, List.length_cons] at h ⊢
        simp [runNumbers_cons, List.getElem_append, h]
      simp only [e, List.getElem_cons_succ, List.getElem_append_right (Nat.le_of_not_lt h)]
      exact ih _ hq'

end Runs

/-! ### Unique values of a list -/

section Unique

variable {α : Type u}

/-- The entries of `l` with their positions, sorted stably for `le`. -/
def sortedEntries (le : α → α → Bool) (l : List α) : List (α × Nat) :=
  l.zipIdx.mergeSort fun p q => le p.1 q.1

/-- The runs of entries of `l` equal for `==`, after a stable sort for `le`. -/
def uniqueRuns [BEq α] (le : α → α → Bool) (l : List α) : List ((α × Nat) × List (α × Nat)) :=
  runs (fun p q => p.1 == q.1) (sortedEntries le l)

/-- The unique values of `l`: the first entry of each run. -/
def uniqueValuesList [BEq α] (le : α → α → Bool) (l : List α) : List α :=
  (uniqueRuns le l).map (·.1.1)

/-- The position in `l` of the first occurrence of each unique value. -/
def uniqueIndicesList [BEq α] (le : α → α → Bool) (l : List α) : List Nat :=
  (uniqueRuns le l).map (·.1.2)

/-- The number of occurrences of each unique value. -/
def uniqueCountsList [BEq α] (le : α → α → Bool) (l : List α) : List Nat :=
  (uniqueRuns le l).map (·.2.length + 1)

/-- The number of the run of each entry, from the sorted entries `se` with their positions and their
runs `rs`. The run of entry `i` is found through the position of `i` in the sorted entries, given by
`argsortList` of the positions after the sort. -/
def inverseOfRuns (se : List (α × Nat)) (rs : List ((α × Nat) × List (α × Nat))) : List Nat :=
  let numbers := (runNumbers rs).toArray
  (argsortList (fun a b => decide (a ≤ b)) (se.map (·.2))).map fun p => numbers[p]?.getD 0

/-- The number of the unique value of each entry of `l` (`mem_runs_uniqueInverse`). -/
def uniqueInverseList [BEq α] (le : α → α → Bool) (l : List α) : List Nat :=
  inverseOfRuns (sortedEntries le l) (uniqueRuns le l)

section Sorted

variable (le : α → α → Bool) (l : List α)

@[simp] theorem length_sortedEntries : (sortedEntries le l).length = l.length := by
  simp [sortedEntries]

theorem mem_sortedEntries {p : α × Nat} (hp : p ∈ sortedEntries le l) :
    ∃ h : p.2 < l.length, l[p.2] = p.1 := by
  rw [sortedEntries, List.mem_mergeSort] at hp
  exact getElem_snd_of_mem_zipIdx hp

/-- The positions after the sort are a permutation of the positions of `l`. -/
theorem map_snd_sortedEntries_perm :
    ((sortedEntries le l).map (·.2)).Perm (List.range l.length) := by
  have := (List.mergeSort_perm l.zipIdx fun p q => le p.1 q.1).map (·.2)
  rw [List.zipIdx_map_snd, List.range'_eq_map_range] at this
  simpa [sortedEntries] using this

theorem mergeSort_map_snd_sortedEntries :
    ((sortedEntries le l).map (·.2)).mergeSort (fun a b => decide (a ≤ b)) = List.range l.length := by
  apply List.Perm.eq_of_pairwise (le := fun a b : Nat => a ≤ b)
  · intro a b _ _ hab hba; exact Nat.le_antisymm hab hba
  · have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c hab hbc => by simp at *; lia) (fun a b => by simp; lia)
      ((sortedEntries le l).map (·.2))
    simpa using this
  · exact List.pairwise_lt_range.imp Nat.le_of_lt
  · exact (List.mergeSort_perm _ _).trans (map_snd_sortedEntries_perm le l)

end Sorted

variable [BEq α] (le : α → α → Bool) (l : List α)

@[simp] theorem flatMap_uniqueRuns : (uniqueRuns le l).flatMap runList = sortedEntries le l :=
  flatMap_runs _ _

/-- The unique values are sorted, for a transitive and total comparison. -/
theorem pairwise_uniqueValues (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) :
    (uniqueValuesList le l).Pairwise fun a b => le a b := by
  have hs : (sortedEntries le l).Pairwise fun p q => le p.1 q.1 :=
    List.pairwise_mergeSort (le := fun p q : α × Nat => le p.1 q.1)
      (fun _ _ _ h1 h2 => trans _ _ _ h1 h2) (fun _ _ => total _ _) _
  have := hs.sublist (heads_runs_sublist (fun p q : α × Nat => p.1 == q.1) (sortedEntries le l))
  rw [List.pairwise_map] at this
  simpa [uniqueValuesList, uniqueRuns, List.pairwise_map] using this

/-- The runs are maximal: the last entry of run `k` is not equal for `==` to the first entry of run
`k + 1`, which is the unique value `k + 1`. -/
theorem not_beq_uniqueRuns (k : Nat) (hk : k + 1 < (uniqueRuns le l).length) :
    ((runLast (uniqueRuns le l)[k]).1 == ((uniqueRuns le l)[k + 1]).1.1) = false :=
  not_rel_runs (fun p q : α × Nat => p.1 == q.1) (sortedEntries le l) k hk

/-- The entry of `l` at the position of the first occurrence of a unique value is that value. -/
theorem getElem_uniqueIndices (k : Nat) (hk : k < (uniqueIndicesList le l).length) :
    ∃ h : (uniqueIndicesList le l)[k] < l.length,
      l[(uniqueIndicesList le l)[k]] =
        (uniqueValuesList le l)[k]'(by simpa [uniqueValuesList, uniqueIndicesList] using hk) := by
  have hk' : k < (uniqueRuns le l).length := by simpa [uniqueIndicesList] using hk
  have hmem : ((uniqueRuns le l)[k]).1 ∈ sortedEntries le l := by
    rw [← flatMap_uniqueRuns, List.mem_flatMap]
    exact ⟨_, List.getElem_mem hk', by simp [runList]⟩
  obtain ⟨h1, h2⟩ := mem_sortedEntries le l hmem
  simp only [uniqueIndicesList, uniqueValuesList, List.getElem_map]
  exact ⟨h1, h2⟩

/-- The numbers of occurrences add up to the number of entries. -/
theorem sum_uniqueCounts : (uniqueCountsList le l).sum = l.length := by
  have := congrArg List.length (flatMap_uniqueRuns le l)
  rw [List.length_flatMap, length_sortedEntries] at this
  rw [← this]
  simp [uniqueCountsList, runList]

@[simp] theorem length_uniqueInverse : (uniqueInverseList le l).length = l.length := by
  simp [uniqueInverseList, inverseOfRuns]

/-- Entry `i` of `l` belongs to the run of number `inverse[i]`. -/
theorem mem_runs_uniqueInverse (i : Nat) (hi : i < (uniqueInverseList le l).length) :
    ∃ h : (uniqueInverseList le l)[i] < (uniqueRuns le l).length,
      (l[i]'(by simpa using hi), i) ∈ runList (uniqueRuns le l)[(uniqueInverseList le l)[i]] := by
  let perm := (sortedEntries le l).map (·.2)
  let q := argsortList (fun a b => decide (a ≤ b)) perm
  have hq : i < q.length := by simpa [q, perm] using hi
  have hqi : q[i] < perm.length := argsortList_lt _ _ hq
  -- `q[i]` is the position of `i` after the sort.
  have hperm : perm[q[i]] = i := by
    have := getElem_getElem_argsortList (fun a b => decide (a ≤ b)) perm hq
    rw [this]
    simp only [perm, mergeSort_map_snd_sortedEntries, List.getElem_range]
  have hqi' : q[i] < (sortedEntries le l).length := by simpa [perm] using hqi
  have hnum : q[i] < (runNumbers (uniqueRuns le l)).length := by simpa using hqi'
  have hinv : (uniqueInverseList le l)[i] = (runNumbers (uniqueRuns le l))[q[i]] := by
    simp only [uniqueInverseList, inverseOfRuns, List.getElem_map, List.getElem?_toArray]
    rw [List.getElem?_eq_getElem hnum, Option.getD_some]
  have hentry : (sortedEntries le l)[q[i]] = (l[i]'(by simpa using hi), i) := by
    obtain ⟨h1, h2⟩ := mem_sortedEntries le l (List.getElem_mem hqi')
    have h3 : ((sortedEntries le l)[q[i]]).2 = i := by simpa [perm] using hperm
    refine Prod.ext ?_ h3
    rw [← h2]
    exact getElem_congr_idx h3
  have hmem := getElem_flatMap_mem (uniqueRuns le l) q[i] (by simpa using hqi')
  simp only [flatMap_uniqueRuns] at hmem
  refine ⟨by rw [hinv]; exact runNumbers_lt _ _ _, ?_⟩
  rw [← hentry]
  simp only [hinv]
  exact hmem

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

@[simp] theorem shape_uniqueInverseBy : (a.uniqueInverseBy le).shape = a.shape := rfl

theorem getElem_uniqueInverseBy (j : List Nat) (hj : InBounds j (a.uniqueInverseBy le).shape) :
    (a.uniqueInverseBy le)[j] =
      (uniqueInverseList le a.toList)[flatIndex a.shape j]'(by simpa using flatIndex_lt hj) := by
  simp [uniqueInverseBy]

/-- The unique value of number `inverse[j]` is equal for `==`, through a chain of entries equal for
`==`, to the entry at `j`: precisely, the entry at `j` belongs to the run of that unique value. -/
theorem mem_runs_uniqueInverseBy (j : List Nat) (hj : InBounds j (a.uniqueInverseBy le).shape) :
    ∃ h : (a.uniqueInverseBy le)[j] < (uniqueRuns le a.toList).length,
      (a[j]'(shape_uniqueInverseBy le a ▸ hj), flatIndex a.shape j) ∈
        runList (uniqueRuns le a.toList)[(a.uniqueInverseBy le)[j]] := by
  have hj' : InBounds j a.shape := hj
  have hk : flatIndex a.shape j < (uniqueInverseList le a.toList).length := by
    simpa using flatIndex_lt hj'
  obtain ⟨h1, h2⟩ := mem_runs_uniqueInverse le a.toList _ hk
  have e : a[j]'hj' = a.toList[flatIndex a.shape j]'(by simpa using flatIndex_lt hj') := by
    rw [getElem_eq_toArray]; simp [toList]
  rw [getElem_uniqueInverseBy, e]
  exact ⟨h1, h2⟩

/-- `unique_all`, with NumPy's sort order. The entries are sorted once for the four results, which
are those of `uniqueValuesBy`, `uniqueIndicesBy`, `uniqueInverseBy` and `uniqueCountsBy`
(`uniqueAll_values`, …). -/
def uniqueAll [SortOrder α] : UniqueAll α :=
  let se := sortedEntries SortOrder.le a.toList
  let rs := runs (fun p q : α × Nat => p.1 == q.1) se
  { values := ofList1 (rs.map (·.1.1))
    indices := ofList1 (rs.map (·.1.2))
    inverseIndices := ofArray a.shape (inverseOfRuns se rs).toArray
      (by simpa [uniqueInverseList, uniqueRuns] using length_uniqueInverse SortOrder.le a.toList)
    counts := ofList1 (rs.map (·.2.length + 1)) }

theorem uniqueAll_values [SortOrder α] : a.uniqueAll.values = a.uniqueValuesBy SortOrder.le := rfl

theorem uniqueAll_indices [SortOrder α] : a.uniqueAll.indices = a.uniqueIndicesBy SortOrder.le := rfl

theorem uniqueAll_inverseIndices [SortOrder α] :
    a.uniqueAll.inverseIndices = a.uniqueInverseBy SortOrder.le := rfl

theorem uniqueAll_counts [SortOrder α] : a.uniqueAll.counts = a.uniqueCountsBy SortOrder.le := rfl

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

namespace NDArray

variable {α : Type u} [Storage α]

/-- Whether each entry of `x1` is related by `eq` to some entry of `x2`, or, if `invert`, to none. -/
def isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool := false) : NDArray Bool :=
  let xs := x2.toList
  x1.map fun x => xs.any (eq x ·) != invert

@[simp] theorem shape_isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool) :
    (isinBy eq x1 x2 invert).shape = x1.shape := rfl

theorem getElem_isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool) (j : List Nat)
    (hj : InBounds j (isinBy eq x1 x2 invert).shape) :
    (isinBy eq x1 x2 invert)[j] = (x2.toList.any (eq x1[j] ·) != invert) :=
  getElem_map _ x1 j hj

/-- The entry of `isinBy eq x1 x2` at `j` is true exactly when some entry of `x2` is related to the
entry of `x1` at `j`. -/
theorem getElem_isinBy_false (eq : α → α → Bool) (x1 x2 : NDArray α) (j : List Nat)
    (hj : InBounds j (isinBy eq x1 x2 false).shape) :
    (isinBy eq x1 x2 false)[j] = true ↔ ∃ e ∈ x2.toList, eq x1[j] e = true := by
  rw [getElem_isinBy]
  simp [List.any_eq_true]

/-- `isin` as in the array API, with `==`: for floats, NaN is in no array, and `0.0` is in an array
containing `-0.0`, as in NumPy. -/
def isin [BEq α] (x1 x2 : NDArray α) (invert : Bool := false) : NDArray Bool :=
  isinBy (· == ·) x1 x2 invert

end NDArray

end Numeric
