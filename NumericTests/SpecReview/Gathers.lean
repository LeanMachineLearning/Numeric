/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Review of the gathers and layout operations

Phase 2 of `PLAN-specs-as-definitions.md` sorts the array operations of `Numeric.NDArray.Affine`,
`Manipulation`, `Join`, `Dims`, `Diagonal`, `Pad`, `Split` and `Rearrange` that have no `@[csimp]`
twin into two groups:

* `compositions`: specifications written as compositions. Their bodies use specifications, other
  compositions, and list, `Option`, `Nat` and shape logic, with no buffer access, no call to a
  twin or a kernel, no case split that exists only for speed and no well-founded recursion. Those
  that the kernel evaluates are exposed, with `decide +kernel` checks in
  `NumericTests/DecideGathers.lean`.
* `kernels`: code used only inside the `*Impl` twins of specifications (or inside other kernels).

The operations that are not compositions get a specification with a `@[csimp]` twin, which
`NumericTests/SpecCoverage.lean` lists.
-/

namespace NumericTests.SpecReview.Gathers

open Lean

/-- The array operations of the gathers and layout modules that are specifications written as
compositions. -/
def compositions : List Name := [
  -- `Manipulation`
  -- The building block of the specifications: `ofFn` of an index map.
  ``Numeric.NDArray.gather,
  ``Numeric.NDArray.reshape?, ``Numeric.NDArray.flatten, ``Numeric.NDArray.permuteDims?,
  ``Numeric.NDArray.matrixTranspose, ``Numeric.NDArray.moveaxis?, ``Numeric.NDArray.expandDims,
  ``Numeric.NDArray.expandDims?,
  -- `Join`
  ``Numeric.NDArray.concatFlat, ``Numeric.NDArray.concat?, ``Numeric.NDArray.stack?,
  ``Numeric.NDArray.unstack, ``Numeric.NDArray.unstack?, ``Numeric.NDArray.tile?,
  ``Numeric.NDArray.repeat?, ``Numeric.NDArray.squeeze, ``Numeric.NDArray.squeeze?,
  ``Numeric.NDArray.flip?, ``Numeric.NDArray.roll?,
  -- Its permutation `moveaxesPerm` is a specification with a twin, which sorts with
  -- `List.mergeSortFuel`.
  ``Numeric.NDArray.moveaxes?,
  -- `Dims`
  ``Numeric.NDArray.atLeast2d, ``Numeric.NDArray.atLeast3d, ``Numeric.NDArray.ravel,
  ``Numeric.NDArray.swapaxes, ``Numeric.NDArray.swapaxes?, ``Numeric.NDArray.vstack?,
  -- The kernel does not evaluate it yet: `atLeast1d`, in `Numeric.NDArray.Statistics`, is not
  -- exposed.
  ``Numeric.NDArray.hstack?,
  ``Numeric.NDArray.dstack?, ``Numeric.NDArray.columnStack?,
  -- `Diagonal`
  ``Numeric.NDArray.diagMatrix, ``Numeric.NDArray.diag?, ``Numeric.NDArray.outer,
  ``Numeric.NDArray.argwhere,
  -- The pairwise `sum` of the diagonals.
  ``Numeric.NDArray.trace?,
  -- `Split`
  -- `ofArray` of `Array.ofFn`, which the kernel evaluates.
  ``Numeric.NDArray.rangeIndices,
  ``Numeric.NDArray.sliceAxis,
  -- Structural recursion on the division points.
  ``Numeric.NDArray.piecesBetween,
  ``Numeric.NDArray.arraySplit?, ``Numeric.NDArray.split?, ``Numeric.NDArray.hsplit?,
  ``Numeric.NDArray.vsplit?, ``Numeric.NDArray.dsplit?,
  -- `Rearrange`
  -- Its order `lexsortOrder` is a specification with a twin, which sorts with `argsortListFuel`.
  ``Numeric.NDArray.lexsort?,
  -- The case of an empty `a` is NumPy's (zeros), not a fast path.
  ``Numeric.NDArray.resize,
  -- The kernel does not evaluate it: it parses `trim` with `String.toLower`, and slices with
  -- `index?`. `nonzeroBox`, the box it slices to, evaluates.
  ``Numeric.NDArray.trimZeros?]

/-- The array operations of the gathers and layout modules used only inside the `*Impl` twins of
specifications, or inside other kernels. -/
def kernels : List Name := [
  -- An affine gather from an index map with an affine certificate: in `permuteDimsImpl`,
  -- `selectImpl`, `flipImpl`, `indexImpl`, `fiberImpl` and `broadcastToImpl`.
  ``Numeric.NDArray.gatherCert,
  -- In `gatherAxisImpl`.
  ``Numeric.NDArray.gatherAxisAux,
  -- In `padImpl?`: `full`, then `setIndex` of `a`.
  ``Numeric.NDArray.padConstant,
  -- In `padImpl?`: one `take` per axis.
  ``Numeric.NDArray.padFrom,
  -- In `padFrom`.
  ``Numeric.padIndices,
  -- In `rollImpl`: one `rollAxis` per axis.
  ``Numeric.NDArray.rollFrom,
  -- In `rollFrom`; it returns `a` itself for a shift of `0`.
  ``Numeric.NDArray.rollAxis,
  -- In `rollFlatImpl`.
  ``Numeric.NDArray.rollFlatBy,
  -- In `lexsortOrderImpl`: one stable sort, by `Storage.argsortLanes`.
  ``Numeric.NDArray.lexsortStep]

end NumericTests.SpecReview.Gathers
