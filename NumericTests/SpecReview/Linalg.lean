/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Review of linear algebra, products and creation

Phase 2 of `PLAN-specs-as-definitions.md` reviews the array operations of
`Numeric.NDArray.Linalg`, `Numeric.NDArray.Products`, `Numeric.NDArray.Contraction` and
`Numeric.NDArray.Creation` that are neither a `!` wrapper, nor a specification with a `@[csimp]`
twin, nor such a twin (`Numeric.Storage.Matmul` has no array operation). Each one is in one of two
lists:

* `compositions`: definitions that read as specifications, built from specified operations, other
  compositions and plain list, `Option`, `Nat` and shape logic, without buffers, `*Impl` twins,
  buffer kernels, case splits that exist only for speed or well-founded recursion. They are
  exposed, so that the kernel evaluates them (`NumericTests/DecideLinalg.lean`);
* `kernels`: code used only inside twins, which needs no specification of its own.

The one operation that was neither, `conjugate`, whose code returned `a` itself on a real type, is
now the specification `a.mapSame Conjugate.conj` with the twin `conjugateImpl`.

Names are written with double backticks, so that a misspelled or deleted name fails the build.
-/

open Lean

namespace NumericTests.SpecReview.Linalg

/-- The compositions of specified operations. -/
def compositions : List Name := [
  /- `Numeric.NDArray.Linalg` -/
  -- `matmulCore`, once the shapes are split into batch and matrix axes (`splitLast2?`).
  ``Numeric.NDArray.matmulND?,
  -- A vector argument is reshaped to a matrix (`reshape?`): NumPy's semantics, not a fast path.
  ``Numeric.NDArray.matmul?,
  ``Numeric.NDArray.matmul,
  -- The factors of `tensordot`, reshaped to matrices.
  ``Numeric.NDArray.tdLeft,
  ``Numeric.NDArray.tdRight,
  -- `matmulCore` of `tdLeft` and `tdRight`, reshaped.
  ``Numeric.NDArray.tensordotCore,
  ``Numeric.NDArray.tensordot?,
  ``Numeric.NDArray.tensordot,
  /- `Numeric.NDArray.Contraction` -/
  ``Numeric.NDArray.vecdot?,
  /- `Numeric.NDArray.Products` -/
  -- A 0-dimensional factor is NumPy's product (`zipWith?`), not a fast path; else `tensordotAxes?`.
  ``Numeric.NDArray.dot?,
  ``Numeric.NDArray.inner?,
  -- `tensordotAxes?` of the flattened arrays (`ravel`).
  ``Numeric.NDArray.vdotCore?,
  ``Numeric.NDArray.vdot?,
  /- `Numeric.NDArray.Creation` -/
  ``Numeric.NDArray.empty,
  ``Numeric.NDArray.emptyLike,
  ``Numeric.NDArray.fullLike,
  ``Numeric.NDArray.zerosLike,
  ``Numeric.NDArray.onesLike,
  -- NumPy's floating-point length (`arangeLengthInt?`), then the specification `arangeFill`.
  ``Numeric.NDArray.arange?,
  ``Numeric.NDArray.arangeFloat?,
  ``Numeric.NDArray.logspace,
  ``Numeric.NDArray.identity,
  -- `List.ofFn` of the specification `spreadAlong`.
  ``Numeric.NDArray.meshgrid,
  -- A vector is broadcast to a square matrix (`broadcastTo`), as NumPy does: not a fast path.
  ``Numeric.NDArray.tril?,
  ``Numeric.NDArray.triu?]

/-- The code used only inside twins. -/
def kernels : List Name := [
  -- The buffer loop of `linspaceImpl`.
  ``Numeric.NDArray.linspaceBuild,
  -- `permuteDims?` without a copy when the axes are in place, in `tensordotAxesImpl?`.
  ``Numeric.NDArray.permuteDimsCopy?,
  -- `moveaxis?` without a copy when the axis is already the last one, in `vecdotCoreImpl?`.
  ``Numeric.NDArray.moveaxisLast?]

end NumericTests.SpecReview.Linalg
