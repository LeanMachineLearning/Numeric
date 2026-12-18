/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Review of the zips, maps, broadcasting, elementwise functions and data types

Phase 2 of `PLAN-specs-as-definitions.md` sorts the array operations of `Numeric.NDArray.Basic`,
`Numeric.NDArray.Broadcast`, `Numeric.NDArray.Elementwise`, `Numeric.NDArray.Utility`,
`Numeric.Cast` and `Numeric.AnyArith` that have no `@[csimp]` twin and are not wrappers (the `!`
versions and the `AnyNDArray` dispatchers, which the gate recognizes by name):

* `compositions`: definitions that read as specifications. Their bodies use only specifications
  (`ofFn`, `full`, `map`, `mapSame`, `broadcastTo`, `broadcastIfNeeded`, `zipWith`, `zipWithSame`,
  `zipWith3`, `diffStep`, `diffWith?`), other compositions of the list, their `!` versions, and
  plain list, `Option`, `Nat` and scalar logic: no buffer, no twin or kernel, no case split that
  exists only for speed, no well-founded recursion. Those of `NDArray` are exposed, and
  `NumericTests/DecideZips.lean` evaluates them in the kernel.
* `kernels`: definitions that read buffers and that only the twins call: `zipWithImpl`,
  `zipWithSameImpl` and `zipWith3Impl`.

`eye` was in the review too: it is now a specification with a twin (`eye_eq_eyeImpl`), which builds
the matrix row by row instead of computing a multi-index per entry. `Numeric.Complex`,
`Numeric.DType` and `Numeric.Promotion`, also in the family, define scalar functions and data
types, and no array operation other than dispatchers. The double backticks make a misspelled or
deleted name fail the build.
-/

namespace NumericTests.SpecReview.Zips

/-- The compositions of specifications of the family: they need no twin. -/
def compositions : List Lean.Name := [
  -- `Numeric.NDArray.Basic`: creation, through `ofArray` and `full`.
  ``Numeric.NDArray.ofArray?, ``Numeric.NDArray.ofArray1, ``Numeric.NDArray.ofList1,
  ``Numeric.NDArray.zeros, ``Numeric.NDArray.ones, ``Numeric.NDArray.scalar,
  -- `Numeric.Cast`: a `map`.
  ``Numeric.NDArray.astype,
  -- `Numeric.NDArray.Broadcast`: the `?` versions check the shapes, then call the specification.
  ``Numeric.NDArray.broadcastTo?, ``Numeric.NDArray.zipWith?, ``Numeric.NDArray.zipWithSame?,
  -- `Numeric.NDArray.Elementwise`: `zipWith3?` checks the shapes; `positive` is the identity.
  ``Numeric.NDArray.zipWith3?, ``Numeric.NDArray.zipWith3Same!, ``Numeric.NDArray.positive,
  -- Unary functions on real and boolean arrays: `map`s and `mapSame`s of scalar functions.
  ``Numeric.NDArray.abs, ``Numeric.NDArray.floor, ``Numeric.NDArray.ceil, ``Numeric.NDArray.trunc,
  ``Numeric.NDArray.round, ``Numeric.NDArray.isnan, ``Numeric.NDArray.isinf,
  ``Numeric.NDArray.isfinite, ``Numeric.NDArray.square, ``Numeric.NDArray.reciprocal,
  ``Numeric.NDArray.sign, ``Numeric.NDArray.signbit, ``Numeric.NDArray.sqrt, ``Numeric.NDArray.exp,
  ``Numeric.NDArray.expm1, ``Numeric.NDArray.log, ``Numeric.NDArray.log1p, ``Numeric.NDArray.log2,
  ``Numeric.NDArray.log10, ``Numeric.NDArray.sin, ``Numeric.NDArray.cos, ``Numeric.NDArray.tan,
  ``Numeric.NDArray.asin, ``Numeric.NDArray.acos, ``Numeric.NDArray.atan, ``Numeric.NDArray.sinh,
  ``Numeric.NDArray.cosh, ``Numeric.NDArray.tanh, ``Numeric.NDArray.asinh, ``Numeric.NDArray.acosh,
  ``Numeric.NDArray.atanh, ``Numeric.NDArray.bitwiseInvert,
  -- Binary functions: `zipWithSame!`s and `zipWith!`s of scalar functions.
  ``Numeric.NDArray.divide, ``Numeric.NDArray.floorDivide, ``Numeric.NDArray.remainder,
  ``Numeric.NDArray.pow, ``Numeric.NDArray.maximum, ``Numeric.NDArray.minimum,
  ``Numeric.NDArray.atan2, ``Numeric.NDArray.hypot, ``Numeric.NDArray.copysign,
  ``Numeric.NDArray.nextafter, ``Numeric.NDArray.logaddexp, ``Numeric.NDArray.equal,
  ``Numeric.NDArray.notEqual, ``Numeric.NDArray.less, ``Numeric.NDArray.greater,
  ``Numeric.NDArray.lessEqual, ``Numeric.NDArray.greaterEqual, ``Numeric.NDArray.bitwiseAnd,
  ``Numeric.NDArray.bitwiseOr, ``Numeric.NDArray.bitwiseXor, ``Numeric.NDArray.bitwiseLeftShift,
  ``Numeric.NDArray.bitwiseRightShift,
  -- Logical functions.
  ``Numeric.NDArray.logicalNot, ``Numeric.NDArray.logicalAnd, ``Numeric.NDArray.logicalOr,
  ``Numeric.NDArray.logicalXor,
  -- Complex arrays: the parts, the conjugate, and the complex scalar functions.
  ``Numeric.NDArray.real, ``Numeric.NDArray.imag, ``Numeric.NDArray.conj, ``Numeric.NDArray.cisnan,
  ``Numeric.NDArray.cisinf, ``Numeric.NDArray.cisfinite, ``Numeric.NDArray.cround,
  ``Numeric.NDArray.csign, ``Numeric.NDArray.creciprocal, ``Numeric.NDArray.csqrt,
  ``Numeric.NDArray.cexp, ``Numeric.NDArray.cexpm1, ``Numeric.NDArray.clog,
  ``Numeric.NDArray.clog1p, ``Numeric.NDArray.clog2, ``Numeric.NDArray.clog10,
  ``Numeric.NDArray.csin, ``Numeric.NDArray.ccos, ``Numeric.NDArray.ctan, ``Numeric.NDArray.csinh,
  ``Numeric.NDArray.ccosh, ``Numeric.NDArray.ctanh, ``Numeric.NDArray.casin,
  ``Numeric.NDArray.cacos, ``Numeric.NDArray.catan, ``Numeric.NDArray.casinh,
  ``Numeric.NDArray.cacosh, ``Numeric.NDArray.catanh, ``Numeric.NDArray.cpow,
  ``Numeric.NDArray.cmaximum, ``Numeric.NDArray.cminimum,
  -- `where` and `clip`: a `zipWith3!` and a `zipWith3Same!`.
  ``Numeric.NDArray.«where», ``Numeric.NDArray.clip,
  -- `Numeric.NDArray.Utility`. `diffIter` is a structural recursion on the number of steps;
  -- `diffEdge` broadcasts a 0-dimensional `prepend` or `append`, as NumPy does, which is not a
  -- shortcut: other arrays are concatenated as they are; `diff?` is `diffWith? (· - ·)`.
  ``Numeric.NDArray.diffIter, ``Numeric.NDArray.diffEdge, ``Numeric.NDArray.diffParts,
  ``Numeric.NDArray.diff?,
  -- `broadcastArrays` is a `List.ofFn` of `broadcastIfNeeded`, whose twin keeps an array that has
  -- the common shape.
  ``Numeric.NDArray.broadcastArrays, ``Numeric.NDArray.broadcastArrays?,
  -- `Numeric.AnyArith`: the only dispatcher that is not a plain wrapper of `zipWith?`. It adds
  -- NumPy's rejection of negative integer exponents, read from the entries of the exponents.
  ``Numeric.AnyNDArray.pow?]

/-- The kernels of the family that read buffers, used only inside twins. -/
def kernels : List Lean.Name := [
  -- Row by row, in `zipWithImpl` and `zipWithSameImpl`.
  ``Numeric.NDArray.zipWithRows,
  -- In place in the argument that has the result's shape, in `zipWithSameImpl`.
  ``Numeric.NDArray.zipWithIntoLeft, ``Numeric.NDArray.zipWithIntoRight,
  -- Row by row, in `zipWith3Impl`.
  ``Numeric.NDArray.zipWith3Rows,
  -- Entry by entry, in `zipWith3Impl`: three arrays of the same shape, or an array and two arrays
  -- of one entry.
  ``Numeric.NDArray.zipWith3SameShape,
  ``Numeric.NDArray.zipWith3Scalars,
  -- In place in the first argument, in `zipWith3SameImpl`: an array and two arrays of one entry.
  ``Numeric.NDArray.zipWith3ScalarsSame,
  -- The `ofFn` of `zipWith3`, which `zipWith3Impl` uses for a 0-dimensional result: a
  -- computable copy of the specification, which the twin cannot call.
  ``Numeric.NDArray.zipWith3Gen,
  -- `n` steps of `diffStepImpl`, in `diffWithImpl?`: the code of `diffIter`, which the twin
  -- cannot call (`diffIter_eq_diffIterImpl`).
  ``Numeric.NDArray.diffIterImpl]

end NumericTests.SpecReview.Zips
