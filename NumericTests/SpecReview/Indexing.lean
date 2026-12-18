/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Review of indexing and assignment

Phase 2 of `PLAN-specs-as-definitions.md` reviews the array operations of indexing and assignment
(`Numeric.NDArray.Index`, `AdvancedIndex`, `MultiIndex`, `Assign`, `Edit`) that have no `@[csimp]`
twin, and sorts each into one of three groups:

* `compositions`: specification-shaped compositions. The body uses only specifications, other
  compositions of this list, and plain list, `Option`, `Nat` and shape logic: no buffer, no twin or
  kernel, no case split that exists only for speed, no well-founded recursion. They are exposed, so
  that the kernel evaluates them (`NumericTests/DecideIndexing.lean`).
* `kernels`: buffer kernels called only by the twins of specifications (`fooImpl`) and by other
  kernels of this list.
* implementation-shaped operations, which get a specification and a `@[csimp]` twin: none here.
  Phase 1 gave twins to the operations that do the work (`index`, `setIndex`, `fillIndex`, `take`,
  `takeAlongAxis`, `maskIndex`, `setMaskBy`, `fillMask`, `setIndexArray`, `fillIndexArray`,
  `takeAxes`, …); what remains checks NumPy's arguments around them. `put?`, `place?` and `insert?`,
  which phase 1 left open, already read as specifications (see their comments).

One helper got a twin so that the kernel evaluates `insert?`: `insertPositions`, which is not an
array operation, sorts with `argsortListFuel`, and its twin `insertPositionsImpl` with core's
`List.mergeSort` (`argsortList`), as before. Two other helpers, not array operations, got a twin
for speed: `deleteKeep` (`deleteKeepImpl` marks the deleted positions in a table once) and
`insertTable` (`insertTableImpl` reads the inserted positions from a table and builds an array, in
linear time); and so did the index array `keepIndices` of their positions (`keepIndicesImpl` builds
its buffer in one pass).

The names are written with double backticks, so that a misspelled or deleted name fails the build.
-/

namespace NumericTests.SpecReview.Indexing

open Lean

/-- The specification-shaped compositions of indexing and assignment. -/
def compositions : List Name := [
  -- `Numeric.NDArray.Index`: resolve NumPy's index items, check them, then `index`, `setIndex` or
  -- `fillIndex` on the resolved index.
  ``Numeric.NDArray.index?,
  ``Numeric.NDArray.setIndex?,
  ``Numeric.NDArray.fillIndex?,
  -- The write primitive of the specifications, as `gather` is for reads: a `Fin.foldl` of
  -- `Vector.set` on `toArray`. Noncomputable: only specifications use it.
  ``Numeric.NDArray.scatter,
  -- `Numeric.NDArray.AdvancedIndex`: an `ofFn` of shape with no entries, whose function is never
  -- called.
  ``Numeric.NDArray.emptyWithShape,
  -- The empty results of `take?` and `takeAlongAxis?` are NumPy's (it does not check the indices
  -- when nothing is selected), not fast paths.
  ``Numeric.NDArray.take?,
  ``Numeric.NDArray.indexArray?,
  ``Numeric.NDArray.takeAlongAxis?,
  ``Numeric.NDArray.maskIndex?,
  -- `setMaskBy` at the positions `maskPositions`.
  ``Numeric.NDArray.setMask,
  ``Numeric.NDArray.setMask?,
  ``Numeric.NDArray.fillMask?,
  -- A 0-dimensional index array goes through `setIndex?` and `fillIndex?`, as in NumPy.
  ``Numeric.NDArray.setIndexArray?,
  ``Numeric.NDArray.fillIndexArray?,
  -- `Numeric.NDArray.MultiIndex`: plain list logic on the prepared items.
  ``Numeric.arrAxes,
  -- Index arrays that select nothing are replaced by empty ones, since NumPy does not check them:
  -- the result is the same, so this is NumPy's behavior, not a fast path.
  ``Numeric.NDArray.takeAxes?,
  -- `index` of the basic items, then `takeAxes?`, after `permuteDims` when the arrays are not
  -- adjacent. That `index` copies nothing when it selects every entry is the business of its twin.
  ``Numeric.NDArray.indexArraysCore?,
  ``Numeric.NDArray.indexArrays?,
  -- `Numeric.NDArray.Assign`: NumPy's checks, then a fold of writes on `toArray` (`writeCyclic`),
  -- of the same shape as `scatter` itself. A `scatter` form would need bounds on the resolved
  -- positions and be no shorter.
  ``Numeric.NDArray.put?,
  ``Numeric.NDArray.place?,
  -- `Numeric.NDArray.Edit`
  ``Numeric.NDArray.append?,
  -- The array and the axis on which `delete?`, `deleteMask?` and `insert?` work.
  ``Numeric.NDArray.deleteTarget,
  ``Numeric.NDArray.delete?,
  ``Numeric.NDArray.deleteMask?,
  -- `insert?` is a `take` (along the table `insertTable`) of the `concat?` of the array and the
  -- values broadcast to their block (`insertValues`, `insertAssemble`): already a specification.
  -- Its case split (one position or several) is NumPy's. A `scatter` form would not be shorter,
  -- since the result has another shape than the array.
  ``Numeric.NDArray.insertAssemble,
  ``Numeric.NDArray.insertValues,
  ``Numeric.NDArray.insert?]

/-- The buffer kernels of indexing and assignment, each called only by the twins listed in its
comment and by other kernels of this list. -/
def kernels : List Name := [
  -- `setIndexImpl`, `fillIndexImpl`.
  ``Numeric.NDArray.setFlat,
  ``Numeric.NDArray.scatterIndex,
  -- `scatterMask`, `scatterAxis`.
  ``Numeric.NDArray.scatterBlocks,
  -- `setMaskByImpl`, `fillMaskImpl`.
  ``Numeric.NDArray.scatterMask,
  -- `setIndexArrayImpl`, `fillIndexArrayImpl`.
  ``Numeric.NDArray.scatterAxis,
  -- `takeImpl`: a `gatherAxis` along an axis whose length is an argument.
  ``Numeric.NDArray.takeBy,
  -- `takeAlongAxisImpl`, when no broadcasting is needed.
  ``Numeric.NDArray.takeAlongSame,
  -- `maskIndexImpl`.
  ``Numeric.NDArray.maskIndexBy,
  -- `takeAxesImpl`: Horner's scheme, one broadcasting step per index array (`hornerLoop`), without
  -- a buffer but used only there; the specification `takeAxes` reads `bcastIndices` instead.
  ``Numeric.NDArray.flatPositions,
  ``Numeric.NDArray.hornerLoop]

end NumericTests.SpecReview.Indexing
