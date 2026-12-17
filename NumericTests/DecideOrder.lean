/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of order, sets, search and histograms

The specifications of `Numeric.NDArray.Sort`, `Search` and `Set` that have `@[csimp]` twins,
evaluated by `decide +kernel` on small integer arrays, as in `NumericTests/Decide.lean`.
-/

open Numeric

namespace NumericTests.DecideOrder

/-- `[[3, 1, 2], [1, 3, 1]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[3, 1, 2, 1, 3, 1] rfl

/-! ### Lanes: `mapLanes` and `argsortBy` -/

-- Every row reversed.
example : a23.mapLanes List.reverse (fun _ => List.length_reverse) 1 (by decide) =
    NDArray.ofArray [2, 3] #[2, 1, 3, 1, 3, 1] rfl := by decide +kernel

-- The positions of every row in ascending order: stable, so equal entries keep their order.
example : a23.argsortBy (fun x y => decide (x ≤ y)) 1 (by decide) =
    NDArray.ofArray [2, 3] #[1, 2, 0, 0, 2, 1] rfl := by decide +kernel

-- Every column, in descending order.
example : a23.argsortBy (fun x y => decide (y ≤ x)) 0 (by decide) =
    NDArray.ofArray [2, 3] #[0, 1, 0, 1, 0, 1] rfl := by decide +kernel

/-! ### Search: `searchsortedBy`, `searchsortedSorterBy?` and `nonzeroBy` -/

/-- `[1, 2, 2, 4]`. -/
def s4 : NDArray Int := NDArray.ofArray [4] #[1, 2, 2, 4] rfl

/-- `[[0, 2], [3, 5]]`. -/
def keys : NDArray Int := NDArray.ofArray [2, 2] #[0, 2, 3, 5] rfl

-- NumPy's `side='left'`: before the first entry not below the key.
example : NDArray.searchsortedBy (fun x y => decide (x ≤ y)) s4 keys =
    NDArray.ofArray [2, 2] #[0, 1, 3, 4] rfl := by decide +kernel

-- NumPy's `side='right'`: after the last entry not above the key.
example : NDArray.searchsortedBy (fun x y => decide (x ≤ y)) s4 keys true =
    NDArray.ofArray [2, 2] #[0, 3, 3, 4] rfl := by decide +kernel

/-- `[4, 1, 2, 2]`, which `[1, 2, 3, 0]` sorts. -/
def u4 : NDArray Int := NDArray.ofArray [4] #[4, 1, 2, 2] rfl

example : NDArray.searchsortedSorterBy? (fun x y => decide (x ≤ y)) u4 keys
    (NDArray.ofArray [4] #[1, 2, 3, 0] rfl) = some (NDArray.ofArray [2, 2] #[0, 1, 3, 4] rfl) := by
  decide +kernel

-- NumPy raises when the search reads an index of the sorter out of range.
example : NDArray.searchsortedSorterBy? (fun x y => decide (x ≤ y)) u4 keys
    (NDArray.ofArray [4] #[1, 2, 7, 0] rfl) = none := by decide +kernel

-- The coordinates of the entries other than `1`: `(0, 0)`, `(0, 2)` and `(1, 1)`.
example : NDArray.nonzeroBy (· != 1) a23 =
    [NDArray.ofArray [3] #[0, 0, 1] rfl, NDArray.ofArray [3] #[0, 2, 1] rfl] := by decide +kernel

/-! ### Sets: the unique values and `isinBy` -/

-- The unique values of `[[3, 1, 2], [1, 3, 1]]`, sorted, with the positions of their first
-- occurrences in row-major order, the number of the unique value of each entry, and their counts.
example : a23.uniqueValuesBy (fun x y => decide (x ≤ y)) = NDArray.ofArray [3] #[1, 2, 3] rfl := by
  decide +kernel

example : a23.uniqueIndicesBy (fun x y => decide (x ≤ y)) = NDArray.ofArray [3] #[1, 2, 0] rfl := by
  decide +kernel

example : a23.uniqueInverseBy (fun x y => decide (x ≤ y)) =
    NDArray.ofArray [2, 3] #[2, 0, 1, 0, 2, 0] rfl := by decide +kernel

example : a23.uniqueCountsBy (fun x y => decide (x ≤ y)) = NDArray.ofArray [3] #[3, 1, 2] rfl := by
  decide +kernel

-- With NumPy's order on `Int`.
example : a23.uniqueCounts =
    (NDArray.ofArray [3] #[1, 2, 3] rfl, NDArray.ofArray [3] #[3, 1, 2] rfl) := by decide +kernel

example : a23.uniqueAll.inverseIndices = NDArray.ofArray [2, 3] #[2, 0, 1, 0, 2, 0] rfl := by
  decide +kernel

-- Which entries of `a23` are in `[2, 3]`, and which are not.
example : NDArray.isinBy (· == ·) a23 (NDArray.ofArray [2] #[2, 3] rfl) =
    NDArray.ofArray [2, 3] #[true, false, true, false, true, false] rfl := by decide +kernel

example : NDArray.isinBy (· == ·) a23 (NDArray.ofArray [2] #[2, 3] rfl) true =
    NDArray.ofArray [2, 3] #[false, true, false, true, false, true] rfl := by decide +kernel

end NumericTests.DecideOrder
