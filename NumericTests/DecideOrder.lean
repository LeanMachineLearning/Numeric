/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of order, sets, search and histograms

The specifications of `Numeric.NDArray.Sort`, `Search` and `Set` that have `@[csimp]` twins, and
the compositions of the family that are exposed (`NumericTests/SpecReview/Order.lean`), evaluated by
`decide +kernel` on small integer arrays, as in `NumericTests/Decide.lean`.

Arrays of floats do not reduce in the kernel (`FloatArray.size` does not), nor do `Float.floor`,
`Float.toUInt64` and the conversions of the fixed-width integers to `Float`. So `bincountWeights?`,
`histogram?`, `histogramInt?` and the quantiles are not evaluated here; `digitize?` is, on integers
converted to `float64` by `Float.ofInt` (`intAsTypeFloat`), and the medians of lists are, with an
integer model of their arithmetic (`intQuantileOps`).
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

/-! ### The array API's `sort` and `argsort` -/

-- Every row, in ascending and in descending order.
example : a23.sort 1 (by decide) = NDArray.ofArray [2, 3] #[1, 2, 3, 1, 1, 3] rfl := by
  decide +kernel

example : a23.sort 1 (by decide) true = NDArray.ofArray [2, 3] #[3, 2, 1, 3, 1, 1] rfl := by
  decide +kernel

-- The positions of every column in ascending order, and of every row in descending order: stable,
-- so the two `1`s of the second row keep their order.
example : a23.argsort 0 (by decide) = NDArray.ofArray [2, 3] #[1, 0, 1, 0, 1, 0] rfl := by
  decide +kernel

example : a23.argsort 1 (by decide) true = NDArray.ofArray [2, 3] #[0, 2, 1, 1, 0, 2] rfl := by
  decide +kernel

-- Negative axes, and axes out of range.
example : a23.sort? (some (-2)) = some (NDArray.ofArray [2, 3] #[1, 1, 1, 3, 3, 2] rfl) := by
  decide +kernel

example : a23.argsort? (some (-1)) = some (NDArray.ofArray [2, 3] #[1, 2, 0, 0, 2, 1] rfl) := by
  decide +kernel

example : a23.sort? (some 2) = none := by decide +kernel
example : a23.argsort? (some (-3)) = none := by decide +kernel

/-! ### `searchsorted`, `nonzero` and `count_nonzero` -/

-- NumPy's order on `Int`, on both sides.
example : NDArray.searchsorted s4 keys = NDArray.ofArray [2, 2] #[0, 1, 3, 4] rfl := by
  decide +kernel

example : NDArray.searchsorted? s4 keys true = some (NDArray.ofArray [2, 2] #[0, 3, 3, 4] rfl) := by
  decide +kernel

-- `x1` must be 1-dimensional.
example : NDArray.searchsorted? keys s4 = none := by decide +kernel

example : NDArray.searchsortedSorter? u4 keys (NDArray.ofArray [4] #[1, 2, 3, 0] rfl) =
    some (NDArray.ofArray [2, 2] #[0, 1, 3, 4] rfl) := by decide +kernel

-- The sorter must have the length of `x1`.
example : NDArray.searchsortedSorter? u4 keys (NDArray.ofArray [3] #[1, 2, 3] rfl) = none := by
  decide +kernel

/-- `[[0, 2, 0], [1, 0, 3]]`. -/
def z23 : NDArray Int := NDArray.ofArray [2, 3] #[0, 2, 0, 1, 0, 3] rfl

-- The nonzero entries are at `(0, 1)`, `(1, 0)` and `(1, 2)`.
example : z23.nonzero =
    [NDArray.ofArray [3] #[0, 1, 1] rfl, NDArray.ofArray [3] #[1, 0, 2] rfl] := by decide +kernel

-- NumPy rejects 0-dimensional arrays.
example : (NDArray.scalar (1 : Int)).nonzero? = none := by decide +kernel

example : z23.countNonzero? = some (NDArray.scalar 3) := by decide +kernel

example : z23.countNonzero? (some [-1]) = some (NDArray.ofArray [2] #[1, 2] rfl) := by
  decide +kernel

example : z23.countNonzero? (some [0]) true = some (NDArray.ofArray [1, 3] #[1, 1, 1] rfl) := by
  decide +kernel

example : z23.countNonzero? (some [0, 0]) = none := by decide +kernel

/-! ### `unique_values`, `unique_inverse` and `isin` -/

example : a23.uniqueValues = NDArray.ofArray [3] #[1, 2, 3] rfl := by decide +kernel

example : a23.uniqueInverse =
    (NDArray.ofArray [3] #[1, 2, 3] rfl, NDArray.ofArray [2, 3] #[2, 0, 1, 0, 2, 0] rfl) := by
  decide +kernel

example : NDArray.isin a23 (NDArray.ofArray [2] #[2, 3] rfl) =
    NDArray.ofArray [2, 3] #[true, false, true, false, true, false] rfl := by decide +kernel

example : NDArray.isin a23 (NDArray.ofArray [2] #[2, 3] rfl) true =
    NDArray.ofArray [2, 3] #[false, true, false, true, false, true] rfl := by decide +kernel

/-! ### `bincount` and `digitize` -/

/-- `[1, 3, 1, 0, 3, 3]`, in `int64`. -/
def i6 : NDArray Int64 := NDArray.ofArray [6] #[1, 3, 1, 0, 3, 3] rfl

example : counts [1, 3, 1, 0] 4 = #[1, 2, 0, 1] := by decide +kernel

example : i6.bincount? = some (NDArray.ofArray [4] #[1, 2, 0, 3] rfl) := by decide +kernel

example : i6.bincount? 6 = some (NDArray.ofArray [6] #[1, 2, 0, 3, 0, 0] rfl) := by decide +kernel

-- NumPy raises on negative entries, and on arrays that are not 1-dimensional.
example : (NDArray.ofArray [2] #[(1 : Int64), -1] rfl).bincount? = none := by decide +kernel
example : (NDArray.ofArray [1, 2] #[(1 : Int64), 1] rfl).bincount? = none := by decide +kernel

/-- The conversion of integers to `float64` for `digitize?`'s check of the bins: `Float.ofInt`,
which the kernel evaluates. -/
instance intAsTypeFloat : AsType Int Float := ⟨Float.ofInt⟩

example : monotonicity [2.0, 2.0, 1.0, 1.0, 0.5] = -1 := by decide +kernel
example : monotonicity [1.0, 1.0] = 1 := by decide +kernel
example : monotonicity [1.0, 2.0, 1.5] = 0 := by decide +kernel

-- Increasing bins: the index `i` with `bins[i - 1] ≤ x < bins[i]`, or `bins[i - 1] < x ≤ bins[i]`
-- if `right`.
example : a23.digitize? (NDArray.ofArray [3] #[1, 2, 3] rfl) =
    some (NDArray.ofArray [2, 3] #[3, 1, 2, 1, 3, 1] rfl) := by decide +kernel

example : a23.digitize? (NDArray.ofArray [3] #[1, 2, 3] rfl) true =
    some (NDArray.ofArray [2, 3] #[2, 0, 1, 0, 2, 0] rfl) := by decide +kernel

-- Decreasing bins: the index `i` with `bins[i - 1] > x ≥ bins[i]`.
example : a23.digitize? (NDArray.ofArray [3] #[3, 2, 1] rfl) =
    some (NDArray.ofArray [2, 3] #[0, 2, 1, 2, 0, 2] rfl) := by decide +kernel

-- Bins that are not monotonic.
example : a23.digitize? (NDArray.ofArray [3] #[3, 1, 2] rfl) = none := by decide +kernel

/-! ### Medians of sorted lists

`median?` and the quantiles sort the fibers with `sortedList`, through `flatten`, which the kernel
does not unfold yet. The medians of sorted lists are evaluated with a model of their arithmetic on
the integers. -/

/-- A model of `QuantileOps` on the integers: the mean of two entries is rounded down, NaN is `-1`
and `lerp` takes the nearer entry. -/
instance intQuantileOps : QuantileOps Int Int where
  mean1 x := x
  mean2 x y := (x + y) / 2
  ofEntry x := x
  nan := -1
  isNaN _ := false
  lerp a b t := if t ≥ 0.5 then b else a

example : medianSorted (β := Int) [(1 : Int), 2, 4, 8] = 3 := by decide +kernel
example : medianSorted (β := Int) [(1 : Int), 2, 4] = 2 := by decide +kernel
example : medianSorted (β := Int) ([] : List Int) = -1 := by decide +kernel
example : medianPairSorted (β := Int) [(1 : Int), 2, 4] = 2 := by decide +kernel

-- The quantile `1` is the last entry (NumPy's index `-1`, with the weight `v + 1`).
example : quantileSorted (β := Int) [(1 : Int), 2, 4] 1 = 4 := by decide +kernel

/-! ### `array_equal` -/

example : NDArray.arrayEqual i6 i6 := by decide +kernel

-- Equal entries, but different shapes.
example : NDArray.arrayEqual i6 (i6.reshape [2, 3] rfl) = false := by decide +kernel

end NumericTests.DecideOrder
