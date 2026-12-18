/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Review of the reductions and scans

Phase 2 of `PLAN-specs-as-definitions.md` reviews the array operations of the reductions and scans
(`Numeric.NDArray.Reduce`, `Sum`, `Statistics`, `NanStats`, `Fiber`, `Scan`, `Numeric.AnyReduce`)
that have no `@[csimp]` twin, and sorts each into one of three groups:

* `compositions`: specification-shaped compositions. The body uses only specifications, other
  compositions of this list, and plain list, `Option`, `Nat` and shape logic: no buffer, no twin or
  kernel, no case split that exists only for speed, no well-founded recursion. They are exposed, so
  that the kernel evaluates them (`NumericTests/DecideReductions.lean`).
* `kernels`: buffer kernels called only by the twins of specifications (`fooImpl`) and by other
  kernels of this list.
* implementation-shaped operations, which get a specification and a `@[csimp]` twin: none here,
  since phase 1 gave twins to the operations that needed them (`meanMask`, `varMask`,
  `reduceArgBest?`, `cumulative`, …).

The names are written with double backticks, so that a misspelled or deleted name fails the build.
-/

namespace NumericTests.SpecReview.Reductions

open Lean

/-- The specification-shaped compositions of the reductions and scans. -/
def compositions : List Name := [
  -- `Numeric.NDArray.Reduce`
  ``Numeric.NDArray.reduceAxes,
  ``Numeric.NDArray.reduceAxesFold,
  ``Numeric.NDArray.reduceAxesFoldMap?,
  ``Numeric.NDArray.prod,
  ``Numeric.NDArray.prodMap,
  ``Numeric.NDArray.prodMap?,
  ``Numeric.NDArray.all,
  ``Numeric.NDArray.any,
  -- `Numeric.NDArray.Sum`
  ``Numeric.NDArray.reduceAxesMask,
  ``Numeric.NDArray.sum?,
  ``Numeric.NDArray.sumMap?,
  -- `Numeric.NDArray.Statistics`: the tests `(reducedShape m a.shape).size = 0` of the reductions
  -- without identity are NumPy's errors on empty fibers, not fast paths.
  ``Numeric.NDArray.reduceNonempty?,
  ``Numeric.NDArray.reduceFoldFirstNonempty?,
  ``Numeric.NDArray.max,
  ``Numeric.NDArray.min,
  ``Numeric.NDArray.reduceArg?,
  ``Numeric.NDArray.argmax?,
  ``Numeric.NDArray.argmin?,
  ``Numeric.NDArray.argmax,
  ``Numeric.NDArray.argmin,
  -- `meanMask` and `varMask` are the specifications, with twins; `mean` and `var` parse the axes.
  ``Numeric.NDArray.mean,
  ``Numeric.NDArray.var,
  -- The square root of `var`: the kernel evaluates it once `NDArray.sqrt` (`Elementwise`) is exposed.
  ``Numeric.NDArray.std,
  ``Numeric.NDArray.cumulativeSum,
  ``Numeric.NDArray.cumulativeProd,
  -- The case split is NumPy's: a 0-dimensional array counts as a 1-dimensional one.
  ``Numeric.NDArray.atLeast1d,
  ``Numeric.NDArray.cumulative?,
  ``Numeric.NDArray.cumulativeSum?,
  ``Numeric.NDArray.cumulativeProd?,
  ``Numeric.NDArray.cumulativeSumMap,
  ``Numeric.NDArray.cumulativeProdMap,
  ``Numeric.NDArray.cumulativeSumMap?,
  ``Numeric.NDArray.cumulativeProdMap?,
  -- `Numeric.NDArray.NanStats`
  ``Numeric.NDArray.nanmax?,
  ``Numeric.NDArray.nanmin?,
  -- With `hasAllNaNFiber` (exposed too), a `reduceNonempty?` of `List.all`.
  ``Numeric.NDArray.nanargmax?,
  ``Numeric.NDArray.nanargmin?,
  -- A `reduce` of `NanMeanOps.meanOf` on the fibers as lists, in compiled code too (`reduceImpl`).
  ``Numeric.NDArray.nanmean?,
  -- `max? - min?`: the kernel evaluates it once `zipWith?` (`Broadcast`) is exposed.
  ``Numeric.NDArray.ptp?,
  -- `Numeric.AnyReduce`
  ``Numeric.NDArray.sumAs,
  ``Numeric.NDArray.sumAs?,
  ``Numeric.NDArray.prodAs,
  ``Numeric.NDArray.prodAs?,
  ``Numeric.NDArray.cumulativeSumAs,
  ``Numeric.NDArray.cumulativeSumAs?,
  ``Numeric.NDArray.cumulativeProdAs,
  ``Numeric.NDArray.cumulativeProdAs?]

/-- The buffer kernels of the reductions, each called only by the twins listed in its comment and
by other kernels of this list. -/
def kernels : List Name := [
  -- `reduceFoldImpl`, `reduceFoldFirstImpl`, `varMaskImpl`; `reduceRuns`, `meanBlock`.
  ``Numeric.NDArray.reduceBlockWith,
  -- `sumImpl`, `sumMapImpl`, `meanMaskImpl`.
  ``Numeric.NDArray.reduceRuns,
  -- `reduceRuns`, `meanRunsBlock`.
  ``Numeric.NDArray.reduceRunsBlock,
  -- `reduceFoldFirstUntilImpl?`, along contiguous fibers, else `reduceFoldFirstImpl`'s kernels.
  ``Numeric.NDArray.reduceFoldFirstUntilImpl,
  -- `reduceArgBestUntilImpl?`, along trailing axes.
  ``Numeric.NDArray.reduceArgBlock,
  -- `reduceArgBestUntilImpl?`, along other axes.
  ``Numeric.NDArray.reduceArgStride,
  -- `varMaskImpl`.
  ``Numeric.NDArray.meanBlock,
  -- `varRunsBlock`: `reduceRunsBlock` followed by the divisions, so a kernel, not a composition.
  ``Numeric.NDArray.meanRunsBlock,
  -- `varMaskImpl`.
  ``Numeric.NDArray.varRunsBlock]

end NumericTests.SpecReview.Reductions
