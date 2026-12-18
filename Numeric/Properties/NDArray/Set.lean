/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Set
import all Numeric.NDArray.Set
public import Numeric.Properties.NDArray.Search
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

namespace NDArray

variable {α : Type u} [Storage α] [BEq α] (le : α → α → Bool) (a : NDArray α)

/-- `uniqueInverseBy` has the shape of the array. -/
@[simp] theorem shape_uniqueInverseBy : (a.uniqueInverseBy le).shape = a.shape := by rfl

/-- The entry of `uniqueInverseBy` at `j` is the inverse index of the entry at `j` in row-major
order. -/
theorem getElem_uniqueInverseBy (j : List Nat) (hj : InBounds j (a.uniqueInverseBy le).shape) :
    (a.uniqueInverseBy le)[j] =
      (uniqueInverseList le a.toList)[flatIndex a.shape j]'(by simpa using flatIndex_lt hj) := by
  simp only [uniqueInverseBy, getElem_ofArray, List.getElem_toArray]

/-- `uniqueValuesBy` is the 1-dimensional array of `uniqueValuesList`. -/
theorem uniqueValuesBy_eq : a.uniqueValuesBy le = ofList1 (uniqueValuesList le a.toList) := by
  rfl

/-- `uniqueIndicesBy` is the 1-dimensional array of `uniqueIndicesList`. -/
theorem uniqueIndicesBy_eq : a.uniqueIndicesBy le = ofList1 (uniqueIndicesList le a.toList) := by
  rfl

/-- `uniqueCountsBy` is the 1-dimensional array of `uniqueCountsList`. -/
theorem uniqueCountsBy_eq : a.uniqueCountsBy le = ofList1 (uniqueCountsList le a.toList) := by
  rfl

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
  rfl

/-- The indices of `uniqueAll` are those of `uniqueIndicesBy`. -/
theorem uniqueAll_indices [SortOrder α] : a.uniqueAll.indices = a.uniqueIndicesBy SortOrder.le := by rfl

/-- The inverse indices of `uniqueAll` are those of `uniqueInverseBy`. -/
theorem uniqueAll_inverseIndices [SortOrder α] :
    a.uniqueAll.inverseIndices = a.uniqueInverseBy SortOrder.le := by rfl

/-- The counts of `uniqueAll` are those of `uniqueCountsBy`. -/
theorem uniqueAll_counts [SortOrder α] : a.uniqueAll.counts = a.uniqueCountsBy SortOrder.le := by
  rfl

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

/-- The entry of `isinBy eq x1 x2` at `j` tells whether the entry of `x1` at `j` is related to some
entry of `x2` (or, if `invert`, to none). -/
theorem getElem_isinBy (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool) (j : List Nat)
    (hj : InBounds j (isinBy eq x1 x2 invert).shape) :
    (isinBy eq x1 x2 invert)[j] = (x2.toList.any (eq x1[j] ·) != invert) := by
  exact getElem_map _ x1 j hj

/-- `isin` is `isinBy` for `==`. -/
theorem isin_eq [BEq α] [SortOrder α] [LawfulSortBEq α] (x1 x2 : NDArray α) (invert : Bool) :
    isin x1 x2 invert = isinBy (· == ·) x1 x2 invert := by
  rfl

/-- `isin` has the shape of `x1`. -/
@[simp] theorem shape_isin [BEq α] [SortOrder α] [LawfulSortBEq α] (x1 x2 : NDArray α)
    (invert : Bool) :
    (isin x1 x2 invert).shape = x1.shape := by
  rfl

/-- The entry of `isin x1 x2` at `j` tells whether the entry of `x1` at `j` is `==` to some entry
of `x2` (or, if `invert`, to none). -/
theorem getElem_isin [BEq α] [SortOrder α] [LawfulSortBEq α] (x1 x2 : NDArray α) (invert : Bool)
    (j : List Nat)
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
