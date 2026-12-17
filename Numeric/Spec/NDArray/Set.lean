/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Set
import all Numeric.NDArray.Set
public import Numeric.Spec.NDArray.Search
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort

/-!
# Properties of `Numeric.NDArray.Set`

The theorems about the definitions of `Numeric.NDArray.Set`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Set`.

* Unique values: `uniqueValuesBy_eq`, `uniqueIndicesBy_eq`, `uniqueCountsBy_eq` (1-dimensional
  arrays of the lists `uniqueValuesList`, …), `shape_uniqueInverseBy`, `getElem_uniqueInverseBy`;
  `uniqueAll_values`, …, `uniqueValues_eq`, `uniqueCounts_eq`, `uniqueInverse_eq` for NumPy's
  order.
* The values: sorted (`pairwise_uniqueValuesBy`), entries of the array
  (`mem_toList_of_mem_uniqueValuesBy`), and, for a lawful `==` and an order, exactly the entries
  (`mem_uniqueValuesBy_iff`) without duplicates (`nodup_uniqueValuesBy`).
* The inverse indices give back the array: `beq_uniqueValuesBy_uniqueInverseBy` (for an equivalence
  `==`), `getElem_uniqueValuesBy_uniqueInverseBy` (for a lawful `==`), `mem_runs_uniqueInverseBy`
  (for any `==`, such as that of floats).
* The counts: `getElem_uniqueCountsBy` (for a lawful `==` and an order, the number of entries equal
  to the value), `sum_uniqueCounts`. The indices: `getElem_uniqueIndices`.
* `isin`: `shape_isin`, `getElem_isin`, `getElem_isinBy_false`.
-/

public section


universe u v

open Numeric.Shape

namespace Numeric

/-! ### Runs -/

section Runs

variable {β : Type v} (r : β → β → Bool)

variable {r}

variable (r)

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

/-- The run numbers are below the number of runs. -/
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

section Sorted

variable (le : α → α → Bool) (l : List α)

/-- Each sorted entry is an entry of `l` with its position. -/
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

/-- Sorting the positions after the sort gives back the positions in order. -/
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

/-- The unique values are entries of `l`. -/
theorem mem_of_mem_uniqueValuesList {x : α} (hx : x ∈ uniqueValuesList le l) : x ∈ l := by
  simp only [uniqueValuesList, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hmem : p.1 ∈ sortedEntries le l := by
    rw [← flatMap_uniqueRuns, List.mem_flatMap]
    exact ⟨p, hp, by simp [runList]⟩
  obtain ⟨h1, h2⟩ := mem_sortedEntries le l hmem
  rw [← h2]
  exact List.getElem_mem h1

/-- For an equivalence `==`, the entries of a run are equal for `==` to its first entry. -/
theorem beq_getElem_runList [EquivBEq α] {p : (α × Nat) × List (α × Nat)}
    (hp : p ∈ uniqueRuns le l) : ∀ k (hk : k < (runList p).length),
      (p.1.1 == ((runList p)[k]).1) = true
  | 0, _ => by simp [runList]
  | k + 1, hk => BEq.trans (beq_getElem_runList hp k (by lia))
      (rel_of_mem_runs (fun p q : α × Nat => p.1 == q.1) hp k hk)

/-- For an equivalence `==`, the entries of a run are equal for `==` to its first entry. -/
theorem beq_of_mem_runList [EquivBEq α] {p : (α × Nat) × List (α × Nat)}
    (hp : p ∈ uniqueRuns le l) {q : α × Nat} (hq : q ∈ runList p) : (p.1.1 == q.1) = true := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
  exact beq_getElem_runList le l hp k hk

/-- For an equivalence `==` (for instance a lawful one), the unique value of number `inverse[i]` is
equal for `==` to entry `i` of `l`: the unique values and the inverse indices give back `l`, as
NumPy's `values[inverse]`. -/
theorem beq_uniqueValues_uniqueInverse [EquivBEq α] (i : Nat)
    (hi : i < (uniqueInverseList le l).length) :
    ((uniqueValuesList le l)[(uniqueInverseList le l)[i]]'(by
      simpa [uniqueValuesList] using (mem_runs_uniqueInverse le l i hi).1) ==
        l[i]'(by simpa using hi)) = true := by
  obtain ⟨h, hmem⟩ := mem_runs_uniqueInverse le l i hi
  have := beq_of_mem_runList le l (List.getElem_mem h) hmem
  simpa [uniqueValuesList] using this

/-- For a lawful `==`, the unique value of number `inverse[i]` is entry `i` of `l`: NumPy's
`values[inverse]` gives back `l`. -/
theorem getElem_uniqueValues_uniqueInverse [LawfulBEq α] (i : Nat)
    (hi : i < (uniqueInverseList le l).length) :
    (uniqueValuesList le l)[(uniqueInverseList le l)[i]]'(by
      simpa [uniqueValuesList] using (mem_runs_uniqueInverse le l i hi).1) =
        l[i]'(by simpa using hi) :=
  beq_iff_eq.1 (beq_uniqueValues_uniqueInverse le l i hi)

/-- For a lawful `==`, the unique values are the entries of `l`. -/
theorem mem_uniqueValuesList_iff [LawfulBEq α] {x : α} : x ∈ uniqueValuesList le l ↔ x ∈ l := by
  refine ⟨mem_of_mem_uniqueValuesList le l, fun hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [← getElem_uniqueValues_uniqueInverse le l i (by simpa using hi)]
  exact List.getElem_mem _

/-- The last entry of a run belongs to the run. -/
theorem runLast_mem_runList {β : Type v} (p : β × List β) : runLast p ∈ runList p := by
  rcases p with ⟨x, g⟩
  simp only [runLast, runList]
  cases h : g.getLast? with
  | none => simp
  | some y => simp [List.mem_of_getLast? h]

/-- For a lawful `==`, two consecutive unique values are different. -/
theorem uniqueValues_getElem_ne [LawfulBEq α] (k : Nat)
    (hk : k + 1 < (uniqueValuesList le l).length) :
    (uniqueValuesList le l)[k] ≠ (uniqueValuesList le l)[k + 1] := by
  have hk' : k + 1 < (uniqueRuns le l).length := by simpa [uniqueValuesList] using hk
  have h1 := not_beq_uniqueRuns le l k hk'
  have h2 := beq_of_mem_runList le l (List.getElem_mem (Nat.lt_of_succ_lt hk'))
    (runLast_mem_runList (uniqueRuns le l)[k])
  simp only [beq_iff_eq] at h2
  simp only [uniqueValuesList, List.getElem_map]
  intro h
  rw [← h, h2] at h1
  simp at h1

/-- For a lawful `==` and an order `le` (transitive, total and antisymmetric), the unique values have
no duplicates: with `pairwise_uniqueValues`, they are sorted strictly. -/
theorem nodup_uniqueValuesList [LawfulBEq α] (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) (antisymm : ∀ a b : α, le a b → le b a → a = b) :
    (uniqueValuesList le l).Nodup := by
  have hs := pairwise_uniqueValues le l trans total
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hij) with hlt | heq'
  · have h1 := List.pairwise_iff_getElem.1 hs i (i + 1) hi (by lia) (by lia)
    have h2 := List.pairwise_iff_getElem.1 hs (i + 1) j (by lia) hj hlt
    rw [← heq] at h2
    exact uniqueValues_getElem_ne le l i (by lia) (antisymm _ _ h1 h2)
  · subst heq'
    exact uniqueValues_getElem_ne le l i hj heq

/-- For a lawful `==`, all the entries of a run are its first entry. -/
theorem map_fst_runList_eq_replicate [LawfulBEq α] {p : (α × Nat) × List (α × Nat)}
    (hp : p ∈ uniqueRuns le l) :
    (runList p).map (·.1) = List.replicate (runList p).length p.1.1 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  exact (beq_iff_eq.1 (beq_of_mem_runList le l hp hq)).symm

/-- For a lawful `==` and an order `le` (transitive, total and antisymmetric), the number of
occurrences of unique value `k` is the number of entries of `l` equal to it. -/
theorem getElem_uniqueCountsList [LawfulBEq α] (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) (antisymm : ∀ a b : α, le a b → le b a → a = b)
    (k : Nat) (hk : k < (uniqueCountsList le l).length) :
    (uniqueCountsList le l)[k] = l.count ((uniqueValuesList le l)[k]'(by
      simpa [uniqueValuesList, uniqueCountsList] using hk)) := by
  have hk' : k < (uniqueRuns le l).length := by simpa [uniqueCountsList] using hk
  have hnd := nodup_uniqueValuesList le l trans total antisymm
  generalize hv : (uniqueValuesList le l)[k]'(by simpa [uniqueValuesList, uniqueCountsList] using hk) = v
  have hvk : ((uniqueRuns le l)[k]).1.1 = v := by
    rw [← hv]; simp [uniqueValuesList]
  rw [← (List.mergeSort_perm l le).count_eq, ← map_fst_mergeSort_zipIdx]
  change _ = ((sortedEntries le l).map (·.1)).count v
  rw [← flatMap_uniqueRuns, List.map_flatMap, List.count_flatMap]
  -- the runs other than run `k` have no entry equal to `v`
  have hg : ∀ m (hm : m < (uniqueRuns le l).length),
      (List.count v ∘ fun p => (runList p).map (·.1)) (uniqueRuns le l)[m] =
        if m = k then (runList (uniqueRuns le l)[k]).length else 0 := by
    intro m hm
    simp only [Function.comp, map_fst_runList_eq_replicate le l (List.getElem_mem hm),
      List.count_replicate]
    by_cases hmk : m = k
    · subst hmk; simp [hvk]
    · have hne : ((uniqueRuns le l)[m]).1.1 ≠ v := by
        rw [← hvk]
        intro h
        have := List.pairwise_iff_getElem.1 hnd
        rcases Nat.lt_or_gt_of_ne hmk with hlt | hlt
        · exact this m k (by simpa [uniqueValuesList] using hm)
            (by simpa [uniqueValuesList] using hk') hlt (by simpa [uniqueValuesList] using h)
        · exact this k m (by simpa [uniqueValuesList] using hk')
            (by simpa [uniqueValuesList] using hm) hlt (by simpa [uniqueValuesList] using h.symm)
      simp [hne, hmk]
  conv => rhs; rw [← List.take_append_drop k (uniqueRuns le l),
    List.drop_eq_getElem_cons hk']
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have h1 : (List.map (List.count v ∘ fun p => (runList p).map (·.1))
      ((uniqueRuns le l).take k)).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 hp
    rw [hg m (by lia)]
    simp only [show m ≠ k by lia, ↓reduceIte]
  have h2 : (List.map (List.count v ∘ fun p => (runList p).map (·.1))
      ((uniqueRuns le l).drop (k + 1))).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨m, hm, rfl⟩ := List.mem_drop_iff_getElem.1 hp
    rw [hg (k + 1 + m) (by lia)]
    simp only [show k + 1 + m ≠ k by lia, ↓reduceIte]
  rw [h1, h2, hg k hk']
  simp [uniqueCountsList, runList]

end Unique

/-! ### Unique values of a buffer -/


section Walk

variable {β : Type v} (r : β → β → Bool)

theorem runs_cons_eq (x : β) (xs : List β) : ∃ g gs, runs r (x :: xs) = (x, g) :: gs := by
  match h : runs r xs with
  | [] => exact ⟨[], [], runs_cons_of_nil h⟩
  | (y, g) :: gs =>
    cases hxy : r x y
    · exact ⟨[], _, runs_cons_of_not_rel h hxy⟩
    · exact ⟨_, _, runs_cons_of_rel h hxy⟩

/-- The runs of the image of a list by `f`, for a relation that only depends on the images. -/
theorem runs_map {γ : Type v} (r' : γ → γ → Bool) (f : β → γ) (h : ∀ x y, r x y = r' (f x) (f y))
    (l : List β) : runs r' (l.map f) = (runs r l).map fun p => (f p.1, p.2.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    match hr : runs r xs with
    | [] =>
      rw [hr] at ih
      rw [List.map_cons, runs_cons_of_nil ih, runs_cons_of_nil hr]
      rfl
    | (y, g) :: gs =>
      rw [hr] at ih
      cases hxy : r x y
      · rw [List.map_cons, runs_cons_of_not_rel ih (by rw [← h]; exact hxy),
          runs_cons_of_not_rel hr hxy]
        rfl
      · rw [List.map_cons, runs_cons_of_rel ih (by rw [← h]; exact hxy), runs_cons_of_rel hr hxy]
        rfl

theorem runNumbers_cons_cons (x y : β) (g : List β) (gs : List (β × List β)) :
    runNumbers ((x, y :: g) :: gs) = 0 :: runNumbers ((y, g) :: gs) := by
  simp [runNumbers_cons, List.replicate_succ]

theorem runNumbers_cons_nil (x : β) (rs : List (β × List β)) :
    runNumbers ((x, []) :: rs) = 0 :: (runNumbers rs).map (· + 1) := by
  simp [runNumbers_cons]

theorem set_concat_of_eq {γ : Type v} {L : List γ} {i : Nat} (h : i = L.length) (a x : γ) :
    (L ++ [a]).set i x = L ++ [x] := by
  subst h
  induction L with
  | nil => rfl
  | cons y L ih => simp [ih]

end Walk

section SortedValues

variable {α : Type u} [BEq α] (le : α → α → Bool) (l : List α)

/-- The unique values are the first entries of the runs of the sorted entries. -/
theorem uniqueValuesList_eq_runs :
    uniqueValuesList le l = (runs (· == ·) (l.mergeSort le)).map (·.1) := by
  rw [← map_fst_mergeSort_zipIdx, runs_map (fun p q : α × Nat => p.1 == q.1) (· == ·) (·.1)
    (fun _ _ => rfl), List.map_map]
  rfl

/-- The numbers of occurrences are the lengths of the runs of the sorted entries. -/
theorem uniqueCountsList_eq_runs :
    uniqueCountsList le l = (runs (· == ·) (l.mergeSort le)).map (·.2.length + 1) := by
  rw [← map_fst_mergeSort_zipIdx, runs_map (fun p q : α × Nat => p.1 == q.1) (· == ·) (·.1)
    (fun _ _ => rfl), List.map_map]
  simp [uniqueCountsList, uniqueRuns, sortedEntries, Function.comp_def]

end SortedValues

namespace Storage

variable {α : Type u} [Storage α] [BEq α]

omit [BEq α] in
theorem toArray_setD (b : Buf α) (i : Nat) (x : α) :
    toArray (setD b i x) = (toArray b).setIfInBounds i x := by
  unfold setD Array.setIfInBounds
  split <;> rename_i h
  · simp [← size_eq, h]
  · simp [← size_eq, h]

omit [Storage α] [BEq α] in
theorem inv_step {β : Type v} (perm inv : Array Nat) (k t : Nat) (rs rs' : List (β × List β))
    (hk : k < perm.size) (hlt : perm[k] < inv.size)
    (hne : ∀ m, k < m → (hm : m < perm.size) → perm[m] ≠ perm[k])
    (hold : ∀ m, k + 1 ≤ m → m < perm.size →
      inv[perm[m]!]? = some (rs.length - 1 - (runNumbers rs)[m - (k + 1)]!))
    (ht : t = rs'.length - 1 - (runNumbers rs')[0]!)
    (hshift : ∀ m, k < m → m < perm.size →
      rs'.length - 1 - (runNumbers rs')[m - k]! = rs.length - 1 - (runNumbers rs)[m - (k + 1)]!) :
    ∀ m, k ≤ m → m < perm.size →
      (inv.setIfInBounds perm[k] t)[perm[m]!]? =
        some (rs'.length - 1 - (runNumbers rs')[m - k]!) := by
  intro m hkm hm
  rcases Nat.lt_or_eq_of_le hkm with hkm | rfl
  · rw [getElem!_pos perm m hm, Array.getElem?_setIfInBounds_ne (hne m hkm hm).symm,
      ← getElem!_pos perm m hm, hold m hkm hm, hshift m hkm hm]
  · rw [getElem!_pos perm k hm, Array.getElem?_setIfInBounds_self_of_lt hlt, ht, Nat.sub_self]

/-- The invariant of the walk of `uniqueBuf` once the entries at the sorted positions `k, …` are
processed: `rs` are their runs, stored last run first. -/
def WalkInv (perm : Array Nat) (k : Nat) (rs : List ((α × Nat) × List (α × Nat)))
    (st : RunState α) :
    Prop :=
  (toArray st.vals).toList = (rs.map (·.1.1)).reverse ∧
  st.idxs.toList = (rs.map (·.1.2)).reverse ∧
  st.cnts.toList = (rs.map (·.2.length + 1)).reverse ∧
  ∀ m, k ≤ m → m < perm.size → st.inv[perm[m]!]? = some (rs.length - 1 - (runNumbers rs)[m - k]!)

theorem walkInv_runStep (le : α → α → Bool) (b : Buf α) (x0 : α) (perm : Array Nat)
    (hperm : perm.toList = (sortedEntries le (toArray b).toList).map (·.2)) (k : Nat)
    (hk : k < perm.size) (st : RunState α) (hinv : st.inv.size = perm.size)
    (h : WalkInv perm (k + 1) (runs (fun p q : α × Nat => p.1 == q.1)
      ((sortedEntries le (toArray b).toList).drop (k + 1))) st) :
    WalkInv perm k (runs (fun p q : α × Nat => p.1 == q.1)
      ((sortedEntries le (toArray b).toList).drop k)) (runStep b x0 perm k st) := by
  generalize hl : (toArray b).toList = l at hperm h ⊢
  generalize hse : sortedEntries le l = se at hperm h ⊢
  have hlen : se.length = perm.size := by
    have := congrArg List.length hperm; simp at this; exact this.symm
  have hbl : (toArray b).size = l.length := by rw [← hl]; simp
  -- entry `m` of the sorted order
  have hpm : ∀ m (hm : m < perm.size), perm[m] = (se[m]'(by lia)).2 := by
    intro m hm
    have := congrArg (·[m]?) hperm
    simp only [Array.getElem?_toList, List.getElem?_map] at this
    rw [Array.getElem?_eq_getElem hm, List.getElem?_eq_getElem (by lia)] at this
    simpa using this
  have hsm : ∀ m (hm : m < perm.size),
      ∃ h : perm[m] < l.length,
        getD b perm[m] x0 = l[perm[m]] ∧ l[perm[m]] = (se[m]'(by lia)).1 := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_sortedEntries le l (by rw [hse]; exact List.getElem_mem (by lia) :
      se[m]'(by lia) ∈ sortedEntries le l)
    have e := hpm m hm
    have h1' : perm[m] < l.length := by rw [e]; exact h1
    refine ⟨h1', ?_, by rw [← h2]; exact getElem_congr_idx e⟩
    rw [getD_eq, Array.getElem?_eq_getElem (by lia)]
    simp only [Option.getD_some]
    subst hl
    simp
  have hnodup : perm.toList.Nodup := by
    rw [hperm, ← hse]
    exact (map_snd_sortedEntries_perm le l).nodup_iff.2 List.nodup_range
  have hne : ∀ m, k < m → (hm : m < perm.size) → perm[m] ≠ perm[k] := by
    intro m hkm hm heq
    have := hnodup.eq_of_getElem_eq (i := m) (j := k) (by simpa using hm) (by simpa using hk)
      (by simpa using heq)
    lia
  have hdrop : se.drop k = se[k]'(by lia) :: se.drop (k + 1) := List.drop_eq_getElem_cons (by lia)
  obtain ⟨hv, hi, hc, hm⟩ := h
  obtain ⟨vals, idxs, cnts, inv⟩ := st
  simp only at hv hi hc hm hinv
  obtain ⟨hk1, hx, hxk⟩ := hsm k hk
  have hpk : perm[k]?.getD 0 = perm[k] := by rw [Array.getElem?_eq_getElem hk]; rfl
  simp only [runStep, hpk, hx, hdrop]
  have hsel : se.length = l.length := by rw [← hse]; exact length_sortedEntries le l
  have hlt : perm[k] < inv.size := by rw [hinv]; lia
  have hlenrn : ∀ j, (runNumbers (runs (fun p q : α × Nat => p.1 == q.1) (se.drop j))).length =
      se.length - j := by
    intro j; simp [length_runNumbers, flatMap_runs]
  by_cases hk1 : k + 1 < perm.size
  · obtain ⟨hk1b, hx1, hxk1⟩ := hsm (k + 1) hk1
    have hp1 : perm[k + 1]?.getD 0 = perm[k + 1] := by rw [Array.getElem?_eq_getElem hk1]; rfl
    have hdrop1 : se.drop (k + 1) = se[k + 1]'(by lia) :: se.drop (k + 2) :=
      List.drop_eq_getElem_cons (by lia)
    have hrn := hlenrn (k + 1)
    rw [hdrop1] at hv hi hc hm hrn
    obtain ⟨g, gs, hrs⟩ := runs_cons_eq (fun p q : α × Nat => p.1 == q.1) (se[k + 1]'(by lia))
      (se.drop (k + 2))
    rw [hrs] at hv hi hc hm hrn
    simp only [List.map_cons, List.reverse_cons] at hv hi hc
    have hcs : cnts.size = gs.length + 1 := by
      have := congrArg List.length hc; simpa using this
    simp only [hp1, hx1, hk1, decide_true, Bool.true_and, hxk, hxk1]
    rw [hdrop1]
    cases hR : ((se[k]'(by lia)).1 == (se[k + 1]'(by lia)).1)
    · -- a new run
      rw [runs_cons_of_not_rel hrs hR]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hv]
      · simp [hi, hpm k hk]
      · simp [hc]
      · refine inv_step perm inv k _ _ _ hk hlt hne hm ?_ (fun m hkm hm' => ?_)
        · simp [runNumbers_cons_nil, hcs]
        · rw [runNumbers_cons_nil, show m - k = (m - (k + 1)) + 1 by lia, List.getElem!_cons_succ,
            List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by rw [hrn]; lia)]
          simp only [Option.map_some, Option.getD_some, List.length_cons]
          lia
    · -- the entry joins the next run
      rw [runs_cons_of_rel hrs hR]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [toArray_setD, Array.toList_setIfInBounds, hv, set_concat_of_eq (by simp [hcs])]
        simp
      · rw [Array.toList_setIfInBounds, hi, set_concat_of_eq (by simp [hcs])]
        simp [hpm k hk]
      · have hlast : cnts[cnts.size - 1]?.getD 0 = g.length + 1 := by
          rw [← Array.getElem?_toList, hc, hcs]
          simp
        rw [Array.toList_setIfInBounds, hlast, hc, set_concat_of_eq (by simp [hcs])]
        simp
      · refine inv_step perm inv k _ _ _ hk hlt hne hm ?_ (fun m hkm hm' => ?_)
        · simp [runNumbers_cons_cons, hcs]
        · rw [runNumbers_cons_cons, show m - k = (m - (k + 1)) + 1 by lia, List.getElem!_cons_succ]
          simp
  · have hN : k + 1 = se.length := by lia
    have hdrop1 : se.drop (k + 1) = [] := List.drop_eq_nil_of_le (by lia)
    rw [hdrop1] at hv hi hc hm
    simp only [runs_nil, List.map_nil, List.reverse_nil] at hv hi hc
    have hcs : cnts.size = 0 := by simpa using congrArg List.length hc
    simp only [hk1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hdrop1, runs_cons_of_nil (runs_nil _)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hv, hxk]
    · simp [hi, hpm k hk]
    · simp [hc]
    · refine inv_step perm inv k _ [] _ hk hlt hne (fun m hkm hm' => absurd hm' (by lia)) ?_
        (fun m hkm hm' => absurd hm' (by lia))
      simp [hcs, runNumbers]

omit [Storage α] [BEq α] in
theorem ofFn_rev {γ : Type v} (M : List γ) (r : Nat) (hr : r = M.length) (g : Nat → γ)
    (hg : ∀ i (hi : i < r), g i = M.reverse[i]'(by simp; lia)) :
    List.ofFn (fun j : Fin r => g (r - 1 - j)) = M := by
  apply List.ext_getElem (by simp [hr])
  intro j h1 h2
  simp only [List.getElem_ofFn]
  rw [hg _ (by simp at h1; lia), List.getElem_reverse]
  congr 1
  simp at h1; lia

theorem walkRuns_spec (le : α → α → Bool) (b : Buf α) (x0 : α) (perm : Array Nat)
    (hperm : perm.toList = (sortedEntries le (toArray b).toList).map (·.2)) :
    WalkInv perm 0 (runs (fun p q : α × Nat => p.1 == q.1) (sortedEntries le (toArray b).toList))
      (walkRuns b x0 perm).1 := by
  have hlen : (sortedEntries le (toArray b).toList).length = perm.size := by
    have := congrArg List.length hperm
    simp only [Array.length_toList, List.length_map] at this
    exact this.symm
  unfold walkRuns
  rw [ufold_eq_fold]
  have key := fold_induction (n := perm.size)
    (fun j _ (st : {st : RunState α // st.inv.size = perm.size}) =>
      (⟨runStep b x0 perm (perm.size - 1 - j) st.1, by rw [size_inv_runStep, st.2]⟩ :
        {st : RunState α // st.inv.size = perm.size}))
    ⟨⟨empty perm.size, #[], #[], Array.replicate perm.size 0⟩, by simp⟩
    (fun j (st : {st : RunState α // st.inv.size = perm.size}) =>
      WalkInv perm (perm.size - j) (runs (fun p q : α × Nat => p.1 == q.1)
        ((sortedEntries le (toArray b).toList).drop (perm.size - j))) st.1) ?_ ?_
  · simpa using key
  · rw [Nat.sub_zero, List.drop_eq_nil_of_le (by lia), runs_nil]
    refine ⟨by simp, by simp, by simp, fun m hm hm' => absurd hm' (by lia)⟩
  · intro j hj st ih
    have e1 : perm.size - j = (perm.size - 1 - j) + 1 := by lia
    have e2 : perm.size - (j + 1) = perm.size - 1 - j := by lia
    simp only at ih ⊢
    rw [e1] at ih
    rw [e2]
    exact walkInv_runStep le b x0 perm hperm _ (by lia) st.1 st.2 ih

theorem uniqueBuf_finish (le : α → α → Bool) (l : List α) (x0 : α) (perm : Array Nat)
    (st : RunState α) (hsize : st.inv.size = perm.size)
    (hperm : perm.toList = (sortedEntries le l).map (·.2)) (hpsize : perm.size = l.length)
    (hW : WalkInv perm 0 (runs (fun p q : α × Nat => p.1 == q.1) (sortedEntries le l)) st) :
    (toArray (ofFn st.cnts.size fun j => getD st.vals (st.cnts.size - 1 - j) x0)).toList =
        uniqueValuesList le l ∧
      (Array.ofFn fun j : Fin st.cnts.size => st.idxs[st.cnts.size - 1 - j]?.getD 0).toList =
        uniqueIndicesList le l ∧
      (Array.ofFn fun j : Fin st.cnts.size => st.cnts[st.cnts.size - 1 - j]?.getD 0).toList =
        uniqueCountsList le l ∧
      (st.inv.map (st.cnts.size - 1 - ·)).toList = uniqueInverseList le l := by
  obtain ⟨hv, hi, hc, hm⟩ := hW
  change (toArray st.vals).toList = ((uniqueRuns le l).map (·.1.1)).reverse at hv
  change st.idxs.toList = ((uniqueRuns le l).map (·.1.2)).reverse at hi
  change st.cnts.toList = ((uniqueRuns le l).map (·.2.length + 1)).reverse at hc
  change ∀ m, 0 ≤ m → m < perm.size → st.inv[perm[m]!]? =
    some ((uniqueRuns le l).length - 1 - (runNumbers (uniqueRuns le l))[m - 0]!) at hm
  have hr : st.cnts.size = (uniqueRuns le l).length := by
    simpa using congrArg List.length hc
  have getD_list : ∀ (L : List Nat) (i : Nat) (h : i < L.length), L[i]?.getD 0 = L[i] := by
    intro L i h; rw [List.getElem?_eq_getElem h]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toArray_ofFn, Array.toList_ofFn, uniqueValuesList]
    refine ofFn_rev ((uniqueRuns le l).map (·.1.1)) st.cnts.size (by simp [hr])
      (fun i => getD st.vals i x0) (fun i hi' => ?_)
    rw [getD_eq, ← Array.getElem?_toList, hv, List.getElem?_eq_getElem (by simp; lia)]
    rfl
  · rw [Array.toList_ofFn, uniqueIndicesList]
    refine ofFn_rev ((uniqueRuns le l).map (·.1.2)) st.cnts.size (by simp [hr])
      (fun i => st.idxs[i]?.getD 0) (fun i hi' => ?_)
    rw [← Array.getElem?_toList, hi, getD_list _ _ (by simp; lia)]
  · rw [Array.toList_ofFn, uniqueCountsList]
    refine ofFn_rev ((uniqueRuns le l).map (·.2.length + 1)) st.cnts.size (by simp [hr])
      (fun i => st.cnts[i]?.getD 0) (fun i hi' => ?_)
    rw [← Array.getElem?_toList, hc, getD_list _ _ (by simp; lia)]
  · apply List.ext_getElem
    · simp [uniqueInverseList, inverseOfRuns, hsize, hpsize]
    intro i h1 h2
    simp only [Array.toList_map, List.getElem_map, Array.getElem_toList]
    let P := (sortedEntries le l).map (·.2)
    let Q := argsortList (fun a b => decide (a ≤ b)) P
    have hq : i < Q.length := by simpa [Q, P] using h2
    have hqi : Q[i] < P.length := argsortList_lt _ _ hq
    have hPQ : P[Q[i]] = i := by
      have := getElem_getElem_argsortList (fun a b => decide (a ≤ b)) P hq
      rw [this]
      simp only [P, mergeSort_map_snd_sortedEntries, List.getElem_range]
    have hnum : Q[i] < (runNumbers (uniqueRuns le l)).length := by simpa [P] using hqi
    have hinv : (uniqueInverseList le l)[i] = (runNumbers (uniqueRuns le l))[Q[i]] := by
      simp only [uniqueInverseList, inverseOfRuns, List.getElem_map, List.getElem?_toArray]
      rw [List.getElem?_eq_getElem hnum, Option.getD_some]
    have hlt : Q[i] < perm.size := by simpa [P, hpsize] using hqi
    have hpermQ : perm[Q[i]]! = i := by
      rw [getElem!_pos perm _ hlt, ← Array.getElem_toList]
      simp only [hperm]
      exact hPQ
    have e := hm Q[i] (Nat.zero_le _) hlt
    rw [hpermQ, Nat.sub_zero, getElem!_pos (runNumbers (uniqueRuns le l)) Q[i] hnum] at e
    rw [Array.getElem?_eq_getElem (by rw [hsize, hpsize]; simpa using h2)] at e
    have e' := Option.some.inj e
    have hlt' := runNumbers_lt (uniqueRuns le l) Q[i] hnum
    rw [hinv, e', hr]
    lia

/-- `uniqueBuf` computes the four results of `unique_all`. -/
theorem uniqueBuf_spec (le : α → α → Bool) (b : Buf α) :
    (toArray (uniqueBuf le b).values).toList = uniqueValuesList le (toArray b).toList ∧
    (uniqueBuf le b).indices.toList = uniqueIndicesList le (toArray b).toList ∧
    (uniqueBuf le b).counts.toList = uniqueCountsList le (toArray b).toList ∧
    (uniqueBuf le b).inverse.toList = uniqueInverseList le (toArray b).toList := by
  unfold uniqueBuf
  split
  · rename_i h
    have hl : (toArray b).toList = [] := by
      apply List.eq_nil_of_length_eq_zero; simp [← size_eq, h]
    rw [hl]
    simp [uniqueValuesList, uniqueIndicesList, uniqueCountsList, uniqueInverseList, uniqueRuns,
      sortedEntries, inverseOfRuns, argsortList]
  · rename_i h
    dsimp only
    have hsb := size_eq b
    generalize hl : (toArray b).toList = l
    have hn : size b = l.length := by rw [← hl]; simp [hsb]
    have hb1 : size b = 1 * size b * 1 := by simp
    have hpsize : (argsortLanes le 1 (size b) 1 b hb1 : Array Nat).size = size b :=
      size_argsortLanes le 1 (size b) 1 b hb1
    have hperm : (argsortLanes le 1 (size b) 1 b hb1 : Array Nat).toList =
        (sortedEntries le l).map (·.2) := by
      have := laneA_argsortLanes le 1 (size b) 1 b hb1 (q := 0) (r := 0) (by lia) (by lia)
      rw [laneA_flat (toArray (argsortLanes le 1 (size b) 1 b hb1)) hpsize,
        laneA_flat _ hsb.symm, hl] at this
      exact this
    have hW := walkRuns_spec le b (get b 0 (by lia)) (argsortLanes le 1 (size b) 1 b hb1)
      (by rw [hl]; exact hperm)
    rw [hl] at hW
    generalize walkRuns b (get b 0 (by lia)) (argsortLanes le 1 (size b) 1 b hb1) = st at hW ⊢
    exact uniqueBuf_finish le l (get b 0 (by lia)) _ st.1 st.2 hperm (by rw [hpsize, hn]) hW

/-- The invariant of the walk of `uniqueValuesBuf`: `rs` are the runs of the entries processed so
far, stored last run first. -/
def ValInv (rs : List (α × List α)) (st : ValState α) : Prop :=
  (toArray st.vals).toList = (rs.map (·.1)).reverse ∧
  st.cnts.toList = (rs.map (·.2.length + 1)).reverse

theorem valInv_valStep (s : Buf α) (x0 : α) (k : Nat) (hk : k < size s) (st : ValState α)
    (h : ValInv (runs (· == ·) ((toArray s).toList.drop (k + 1))) st) :
    ValInv (runs (· == ·) ((toArray s).toList.drop k)) (valStep s x0 k st) := by
  have hs := size_eq s
  have hget : ∀ i (hi : i < size s), getD s i x0 = (toArray s).toList[i]'(by simp; lia) := by
    intro i hi
    rw [getD_eq, Array.getElem?_eq_getElem (by lia)]
    simp
  have hll : (toArray s).toList.length = size s := by simp [hs]
  have hdrop : (toArray s).toList.drop k =
      (toArray s).toList[k]'(by lia) :: (toArray s).toList.drop (k + 1) :=
    List.drop_eq_getElem_cons (by lia)
  obtain ⟨hv, hc⟩ := h
  obtain ⟨vals, cnts⟩ := st
  simp only at hv hc
  simp only [valStep, hget k hk, hdrop]
  by_cases hk1 : k + 1 < size s
  · have hdrop1 : (toArray s).toList.drop (k + 1) =
        (toArray s).toList[k + 1]'(by lia) :: (toArray s).toList.drop (k + 2) :=
      List.drop_eq_getElem_cons (by lia)
    rw [hdrop1] at hv hc ⊢
    obtain ⟨g, gs, hrs⟩ := runs_cons_eq (· == ·) ((toArray s).toList[k + 1]'(by lia))
      ((toArray s).toList.drop (k + 2))
    rw [hrs] at hv hc
    simp only [List.map_cons, List.reverse_cons] at hv hc
    have hcs : cnts.size = gs.length + 1 := by
      have := congrArg List.length hc; simpa using this
    simp only [hget (k + 1) hk1, hk1, decide_true, Bool.true_and]
    cases hR : ((toArray s).toList[k]'(by lia) == (toArray s).toList[k + 1]'(by lia))
    · rw [runs_cons_of_not_rel hrs hR]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [hv], by simp [hc]⟩
    · rw [runs_cons_of_rel hrs hR]
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [toArray_setD, Array.toList_setIfInBounds, hv, set_concat_of_eq (by simp [hcs])]
        simp
      · have hlast : cnts[cnts.size - 1]?.getD 0 = g.length + 1 := by
          rw [← Array.getElem?_toList, hc, hcs]
          simp
        rw [Array.toList_setIfInBounds, hlast, hc, set_concat_of_eq (by simp [hcs])]
        simp
  · have hdrop1 : (toArray s).toList.drop (k + 1) = [] := List.drop_eq_nil_of_le (by lia)
    rw [hdrop1] at hv hc ⊢
    simp only [runs_nil, List.map_nil, List.reverse_nil] at hv hc
    simp only [hk1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [runs_cons_of_nil (runs_nil _)]
    exact ⟨by simp [hv], by simp [hc]⟩

theorem walkVals_spec (s : Buf α) (x0 : α) :
    ValInv (runs (· == ·) (toArray s).toList) (walkVals s x0) := by
  have hs := size_eq s
  unfold walkVals
  rw [ufold_eq_fold]
  have key := fold_induction (n := size s)
    (fun j _ (st : ValState α) => valStep s x0 (size s - 1 - j) st)
    ⟨empty (size s), #[]⟩
    (fun j st => ValInv (runs (· == ·) ((toArray s).toList.drop (size s - j))) st) ?_ ?_
  · simpa using key
  · rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp; lia), runs_nil]
    exact ⟨by simp, by simp⟩
  · intro j hj st ih
    have e1 : size s - j = (size s - 1 - j) + 1 := by lia
    have e2 : size s - (j + 1) = size s - 1 - j := by lia
    rw [e1] at ih
    rw [e2]
    exact valInv_valStep s x0 _ (by lia) st ih

/-- `uniqueValuesBuf` computes the unique values and their numbers of occurrences. -/
theorem uniqueValuesBuf_spec (le : α → α → Bool) (b : Buf α) :
    (toArray (uniqueValuesBuf le b).1).toList = uniqueValuesList le (toArray b).toList ∧
    (uniqueValuesBuf le b).2.toList = uniqueCountsList le (toArray b).toList := by
  unfold uniqueValuesBuf
  split
  · rename_i h
    have hl : (toArray b).toList = [] := by
      apply List.eq_nil_of_length_eq_zero; simp [← size_eq, h]
    rw [hl]
    simp [uniqueValuesList, uniqueCountsList, uniqueRuns, sortedEntries]
  · rename_i h
    dsimp only
    have hsb := size_eq b
    have hb1 : size b = 1 * size b * 1 := by simp
    have hsorted :
        (toArray (sortLanes le 1 (size b) 1 b hb1)).toList = (toArray b).toList.mergeSort le := by
      have := laneA_sortLanes le 1 (size b) 1 b hb1 (q := 0) (r := 0) (by lia) (by lia)
      rw [laneA_flat _ (by rw [← size_eq, size_sortLanes]), laneA_flat _ hsb.symm] at this
      exact this
    have hW := walkVals_spec (sortLanes le 1 (size b) 1 b hb1) (get b 0 (by lia))
    rw [hsorted] at hW
    generalize walkVals (sortLanes le 1 (size b) 1 b hb1) (get b 0 (by lia)) = st at hW ⊢
    obtain ⟨hv, hc⟩ := hW
    have hr : st.cnts.size = (runs (· == ·) ((toArray b).toList.mergeSort le)).length := by
      simpa using congrArg List.length hc
    refine ⟨?_, ?_⟩
    · rw [toArray_ofFn, Array.toList_ofFn, uniqueValuesList_eq_runs]
      refine ofFn_rev _ st.cnts.size (by simp [hr]) (fun i => getD st.vals i (get b 0 (by lia)))
        (fun i hi' => ?_)
      rw [getD_eq, ← Array.getElem?_toList, hv, List.getElem?_eq_getElem (by simp; lia)]
      rfl
    · rw [Array.toList_ofFn, uniqueCountsList_eq_runs]
      refine ofFn_rev _ st.cnts.size (by simp [hr]) (fun i => st.cnts[i]?.getD 0) (fun i hi' => ?_)
      rw [← Array.getElem?_toList, hc, List.getElem?_eq_getElem (by simp; lia)]
      rfl

end Storage

namespace NDArray

variable {α : Type u} [Storage α] [BEq α] (le : α → α → Bool) (a : NDArray α)

/-- `uniqueInverseBy` has the shape of the array. -/
@[simp] theorem shape_uniqueInverseBy : (a.uniqueInverseBy le).shape = a.shape := by rfl

/-- The entry of `uniqueInverseBy` at `j` is the inverse index of the entry at `j` in row-major
order. -/
theorem getElem_uniqueInverseBy (j : List Nat) (hj : InBounds j (a.uniqueInverseBy le).shape) :
    (a.uniqueInverseBy le)[j] =
      (uniqueInverseList le a.toList)[flatIndex a.shape j]'(by simpa using flatIndex_lt hj) := by
  have h := (Storage.uniqueBuf_spec le a.buf).2.2.2
  rw [getElem_eq_toArray]
  exact List.getElem_of_eq h _

/-- `uniqueValuesBy` is the 1-dimensional array of `uniqueValuesList`. -/
theorem uniqueValuesBy_eq : a.uniqueValuesBy le = ofList1 (uniqueValuesList le a.toList) := by
  have h := (Storage.uniqueValuesBuf_spec le a.buf).1
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueValuesBy, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [Storage.size_eq, ← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

/-- `uniqueIndicesBy` is the 1-dimensional array of `uniqueIndicesList`. -/
theorem uniqueIndicesBy_eq : a.uniqueIndicesBy le = ofList1 (uniqueIndicesList le a.toList) := by
  have h := (Storage.uniqueBuf_spec le a.buf).2.1
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueIndicesBy, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

/-- `uniqueCountsBy` is the 1-dimensional array of `uniqueCountsList`. -/
theorem uniqueCountsBy_eq : a.uniqueCountsBy le = ofList1 (uniqueCountsList le a.toList) := by
  have h := (Storage.uniqueValuesBuf_spec le a.buf).2
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueCountsBy, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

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

/-- The values of `uniqueAll` are those of `uniqueValuesBy`. -/
theorem uniqueAll_values [SortOrder α] : a.uniqueAll.values = a.uniqueValuesBy SortOrder.le := by
  rw [uniqueValuesBy_eq]
  have h := (Storage.uniqueBuf_spec SortOrder.le a.buf).1
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueAll, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [Storage.size_eq, ← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

/-- The indices of `uniqueAll` are those of `uniqueIndicesBy`. -/
theorem uniqueAll_indices [SortOrder α] : a.uniqueAll.indices = a.uniqueIndicesBy SortOrder.le := by rfl

/-- The inverse indices of `uniqueAll` are those of `uniqueInverseBy`. -/
theorem uniqueAll_inverseIndices [SortOrder α] :
    a.uniqueAll.inverseIndices = a.uniqueInverseBy SortOrder.le := by rfl

/-- The counts of `uniqueAll` are those of `uniqueCountsBy`. -/
theorem uniqueAll_counts [SortOrder α] : a.uniqueAll.counts = a.uniqueCountsBy SortOrder.le := by
  rw [uniqueCountsBy_eq]
  have h := (Storage.uniqueBuf_spec SortOrder.le a.buf).2.2.1
  rw [ext_iff']
  refine ⟨?_, ?_⟩
  · simp only [uniqueAll, ofList1, ofArray1, shape_ofArray, List.size_toArray]
    rw [← Array.length_toList, h]; rfl
  · simp only [ofList1, ofArray1, toArray_ofArray]
    exact Array.toList_inj.1 h

/-- The unique values of an array are entries of the array. -/
theorem mem_toList_of_mem_uniqueValuesBy {x : α} (hx : x ∈ (a.uniqueValuesBy le).toList) :
    x ∈ a.toList := by
  rw [uniqueValuesBy_eq] at hx
  simp only [ofList1, ofArray1, toList, toArray_ofArray, List.toList_toArray] at hx
  exact mem_of_mem_uniqueValuesList le _ hx

/-- For an equivalence `==` (for instance a lawful one), the unique value of number `inverse[j]` is
equal for `==` to the entry of `a` at `j`: NumPy's `values[inverse]` gives back `a`. -/
theorem beq_uniqueValuesBy_uniqueInverseBy [EquivBEq α] (j : List Nat)
    (hj : InBounds j (a.uniqueInverseBy le).shape) :
    ((a.uniqueValuesBy le).toList[(a.uniqueInverseBy le)[j]]'(by
      obtain ⟨h, -⟩ := mem_runs_uniqueInverseBy le a j hj
      simpa [uniqueValuesBy_eq, ofList1, ofArray1, toList, uniqueValuesList] using h) ==
        a[j]'(shape_uniqueInverseBy le a ▸ hj)) = true := by
  have hj' : InBounds j a.shape := hj
  have hk : flatIndex a.shape j < (uniqueInverseList le a.toList).length := by
    simpa using flatIndex_lt hj'
  have := beq_uniqueValues_uniqueInverse le a.toList _ hk
  have e : a[j]'hj' = a.toList[flatIndex a.shape j]'(by simpa using flatIndex_lt hj') := by
    rw [getElem_eq_toArray]; simp [toList]
  rw [e]
  simp only [uniqueValuesBy_eq, ofList1, ofArray1, toList, toArray_ofArray, List.toList_toArray]
  simp only [getElem_uniqueInverseBy]
  exact this

/-- For a lawful `==`, the unique value of number `inverse[j]` is the entry of `a` at `j`: NumPy's
`values[inverse]` gives back `a`. -/
theorem getElem_uniqueValuesBy_uniqueInverseBy [LawfulBEq α] (j : List Nat)
    (hj : InBounds j (a.uniqueInverseBy le).shape) :
    (a.uniqueValuesBy le).toList[(a.uniqueInverseBy le)[j]]'(by
      obtain ⟨h, -⟩ := mem_runs_uniqueInverseBy le a j hj
      simpa [uniqueValuesBy_eq, ofList1, ofArray1, toList, uniqueValuesList] using h) =
        a[j]'(shape_uniqueInverseBy le a ▸ hj) :=
  beq_iff_eq.1 (beq_uniqueValuesBy_uniqueInverseBy le a j hj)

/-- For a lawful `==`, the unique values of an array are its entries. -/
theorem mem_uniqueValuesBy_iff [LawfulBEq α] {x : α} :
    x ∈ (a.uniqueValuesBy le).toList ↔ x ∈ a.toList := by
  rw [uniqueValuesBy_eq]
  simp only [ofList1, ofArray1, toList, toArray_ofArray, List.toList_toArray]
  exact mem_uniqueValuesList_iff le _

/-- For a lawful `==` and an order `le`, the unique values of an array are sorted strictly: sorted
(`pairwise_uniqueValues`) and without duplicates. -/
theorem nodup_uniqueValuesBy [LawfulBEq α] (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) (antisymm : ∀ a b : α, le a b → le b a → a = b) :
    (a.uniqueValuesBy le).toList.Nodup := by
  rw [uniqueValuesBy_eq]
  simp only [ofList1, ofArray1, toList, toArray_ofArray, List.toList_toArray]
  exact nodup_uniqueValuesList le _ trans total antisymm

/-- The unique values of an array are sorted, for a transitive and total comparison. -/
theorem pairwise_uniqueValuesBy (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) :
    (a.uniqueValuesBy le).toList.Pairwise fun a b => le a b := by
  rw [uniqueValuesBy_eq]
  simp only [ofList1, ofArray1, toList, toArray_ofArray, List.toList_toArray]
  exact pairwise_uniqueValues le _ trans total

/-- For a lawful `==` and an order `le`, the number of occurrences of unique value `k` is the number of
entries of the array equal to it. -/
theorem getElem_uniqueCountsBy [LawfulBEq α] (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) (antisymm : ∀ a b : α, le a b → le b a → a = b)
    (k : Nat) (hk : k < (a.uniqueCountsBy le).toList.length) :
    (a.uniqueCountsBy le).toList[k] = a.toList.count ((a.uniqueValuesBy le).toList[k]'(by
      simpa [uniqueValuesBy_eq, uniqueCountsBy_eq, ofList1, ofArray1, toList, uniqueValuesList,
        uniqueCountsList] using hk)) := by
  have hk' : k < (uniqueCountsList le a.toList).length := by
    simpa [uniqueCountsBy_eq, ofList1, ofArray1, toList] using hk
  have := getElem_uniqueCountsList le a.toList trans total antisymm k hk'
  simp only [uniqueValuesBy_eq, uniqueCountsBy_eq, ofList1, ofArray1, toList, toArray_ofArray,
    List.toList_toArray] at this ⊢
  exact this

/-- `uniqueValues` is `uniqueValuesBy` for NumPy's sort order. -/
theorem uniqueValues_eq [SortOrder α] : a.uniqueValues = a.uniqueValuesBy SortOrder.le := by rfl

/-- `uniqueCounts` gives the results of `uniqueValuesBy` and `uniqueCountsBy`. -/
theorem uniqueCounts_eq [SortOrder α] :
    a.uniqueCounts = (a.uniqueValuesBy SortOrder.le, a.uniqueCountsBy SortOrder.le) := by rfl

/-- `uniqueInverse` gives the results of `uniqueValuesBy` and `uniqueInverseBy`. -/
theorem uniqueInverse_eq [SortOrder α] :
    a.uniqueInverse = (a.uniqueValuesBy SortOrder.le, a.uniqueInverseBy SortOrder.le) := by
  rw [← uniqueAll_values, ← uniqueAll_inverseIndices]; rfl

end NDArray

/-! ### `isin` -/

namespace NDArray

variable {α : Type u} [Storage α]

/-- `isinBy` has the shape of `x1`. -/
@[simp] theorem shape_isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool) :
    (isinBy eq x1 x2 invert).shape = x1.shape := by rfl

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

/-- The entry of `isinBy eq x1 x2` at `j` tells whether the entry of `x1` at `j` is related to some
entry of `x2` (or, if `invert`, to none). -/
theorem getElem_isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool) (j : List Nat)
    (hj : InBounds j (isinBy eq x1 x2 invert).shape) :
    (isinBy eq x1 x2 invert)[j] = (x2.toList.any (eq x1[j] ·) != invert) := by
  refine (getElem_map _ x1 j hj).trans ?_
  simp only [anyFrom_eq, List.drop_zero]
  rfl

/-- `isin` is `isinBy` for `==`. -/
theorem isin_eq [BEq α] (x1 x2 : NDArray α) (invert : Bool) :
    isin x1 x2 invert = isinBy (· == ·) x1 x2 invert := by
  rfl

/-- `isin` has the shape of `x1`. -/
@[simp] theorem shape_isin [BEq α] (x1 x2 : NDArray α) (invert : Bool) :
    (isin x1 x2 invert).shape = x1.shape := by
  rfl

/-- The entry of `isin x1 x2` at `j` tells whether the entry of `x1` at `j` is `==` to some entry
of `x2` (or, if `invert`, to none). -/
theorem getElem_isin [BEq α] (x1 x2 : NDArray α) (invert : Bool) (j : List Nat)
    (hj : InBounds j (isin x1 x2 invert).shape) :
    (isin x1 x2 invert)[j] =
      (x2.toList.any ((x1[j]'(by simpa using hj)) == ·) != invert) := by
  rw [getElem_congr_coll (isin_eq x1 x2 invert)]
  exact getElem_isinBy _ x1 x2 invert j _

/-- The entry of `isinBy eq x1 x2` at `j` is true exactly when some entry of `x2` is related to the
entry of `x1` at `j`. -/
theorem getElem_isinBy_false (eq : α → α → Bool) (x1 x2 : NDArray α) (j : List Nat)
    (hj : InBounds j (isinBy eq x1 x2 false).shape) :
    (isinBy eq x1 x2 false)[j] = true ↔ ∃ e ∈ x2.toList, eq x1[j] e = true := by
  rw [getElem_isinBy]
  simp [List.any_eq_true]

end NDArray

end Numeric
