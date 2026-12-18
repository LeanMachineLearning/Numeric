/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Review of the order, set, search, histogram and quantile operations

Phase 2 of `PLAN-specs-as-definitions.md` reviews the operations of `Numeric.NDArray.Sort`,
`Search`, `Set`, `Histogram`, `Quantile` and `Compare` that have no `@[csimp]` twin. Each is in
one of two lists:

* `compositions`: the body uses only specifications, other compositions of this list, and list,
  `Option`, `Nat` and scalar logic; no buffer, no twin or kernel, no case split that exists only for
  speed, no well-founded recursion. They are exposed, so that the kernel evaluates them where their
  dependencies reduce (`NumericTests/DecideOrder.lean`).
* `kernels`: definitions that read buffers, called only by twins (and by each other). Their results
  are buffers, positions or entries, not arrays, so they are not operations for
  `NumericTests/SpecCoverage.lean`; they are listed for the check of phase 3.

No operation of the family is implementation-shaped: the ones that were got their twins in phase 1
(`sortBy`, `argsortBy`, `mapLanes`, `searchsortedBy`, `searchsortedSorterBy?`, `nonzeroBy`,
`ofArrayMap`, the unique values and `isinBy`).
-/

namespace NumericTests.SpecReview.Order

open Lean

/-- The operations of the family that are compositions of specifications. -/
def compositions : List Name := [
  -- `Sort`: NumPy's axis checks, and its 0-dimensional case of `argsort`.
  ``Numeric.NDArray.sort?, ``Numeric.NDArray.argsort?,
  -- `Search`.
  ``Numeric.NDArray.searchsorted, ``Numeric.NDArray.searchsorted?,
  ``Numeric.NDArray.searchsortedSorter?,
  ``Numeric.NDArray.nonzero, ``Numeric.NDArray.nonzero?,
  ``Numeric.NDArray.countNonzeroBy, ``Numeric.NDArray.countNonzero?,
  -- `ofArray` under another name, kept for the statements of `ofArrayLoop_eq` and `ofArrayMap_eq`.
  ``Numeric.NDArray.ofArrayLoop,
  -- `Set`. `uniqueInverse` reads two fields of `uniqueAll`, whose twin sorts once.
  ``Numeric.NDArray.uniqueValues, ``Numeric.NDArray.uniqueInverse,
  -- `Histogram`: folds of lists (`counts`, `weightedCounts`), `searchsorted`, `linspace` and the
  -- reductions `min?` and `max?`. The blocks of `65536` entries of the weighted histograms are
  -- NumPy's order of the sums, not a speed-up.
  ``Numeric.NDArray.bincount?, ``Numeric.NDArray.bincountWeights?, ``Numeric.NDArray.digitize?,
  ``Numeric.NDArray.histogram?, ``Numeric.NDArray.histogramInt?,
  ``Numeric.NDArray.histogramOf, ``Numeric.NDArray.histogramWeightedOf,
  -- `Quantile`: `reduceSorted` (the fibers sorted by `sortedList`: `flatten`, then `sortBy`) of the
  -- statistics of sorted lists, with the same statistics read in place for its code. The
  -- branch of the nan-quantiles on empty arrays is NumPy's early return, and gives the NaNs that
  -- the reduction gives.
  ``Numeric.NDArray.median?, ``Numeric.NDArray.quantile?, ``Numeric.NDArray.percentile?,
  ``Numeric.NDArray.nanmedian?, ``Numeric.NDArray.nanquantile?, ``Numeric.NDArray.nanpercentile?,
  -- `Compare`: `zipWith?` of `closeEntry`.
  ``Numeric.NDArray.isclose?]

/-- The buffer kernels of the family, each called only by the twins named in its comment and by the
kernels of this list. -/
def kernels : List Name := [
  -- The sorts of the lanes of an array along an axis, in `sortByImpl` and `sortImpl`, and in
  -- `argsortByImpl` and `argsortImpl`.
  ``Numeric.NDArray.sortLanesImpl, ``Numeric.NDArray.argsortLanesImpl,
  -- In `reduceSortedImpl`, for the fibers along axes that are not consecutive.
  ``Numeric.NDArray.sortedApply,
  -- `sortLanesImpl`, `isinImpl`, `reduceSortedImpl`, `sortedApply` and `Storage.uniqueValuesBuf`.
  ``Numeric.Storage.sortLanes,
  -- `argsortLanesImpl` (for `argsortByImpl` and `argsortImpl`), `lexsortStep`, and
  -- `Storage.uniqueBuf`.
  ``Numeric.Storage.argsortLanes,
  -- `uniqueIndicesByImpl`, `uniqueInverseByImpl` and `uniqueAllImpl`.
  ``Numeric.Storage.uniqueBuf,
  -- `uniqueValuesByImpl`, `uniqueCountsByImpl` and `uniqueCountsImpl`.
  ``Numeric.Storage.uniqueValuesBuf,
  -- `searchsortedByImpl` and `isinImpl`.
  ``Numeric.Storage.bisectBuf,
  -- `searchsortedSorterByImpl?`.
  ``Numeric.searchLoop, ``Numeric.NDArray.sortedEntryD,
  -- `nonzeroByImpl`, and `argwhereByImpl` (`Numeric.NDArray.Diagonal`).
  ``Numeric.Storage.positions,
  -- `isinByImpl`.
  ``Numeric.Storage.anyFrom]

end NumericTests.SpecReview.Order
