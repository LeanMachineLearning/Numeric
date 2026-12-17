/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of the reductions and scans

The reductions and the cumulative folds are specifications with `@[csimp]` twins (`AGENTS.md`,
"Specifications with a `@[csimp]` twin"): folds of the fibers, as lists, in a fixed order. These
checks evaluate them by `decide +kernel` on small integer arrays, along consecutive axes, which
their code reads in place, and along other axes, which it gathers.
-/

open Numeric

namespace NumericTests.DecideReductions

/-- `[[1, 2, 3], [4, 5, 6]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl

/-- `[[[0, 1, 2], [3, 4, 5]], [[6, 7, 8], [9, 10, 11]]]`, of shape `[2, 2, 3]`. -/
def b223 : NDArray Int := NDArray.ofFn [2, 2, 3] fun j _ =>
  ((j.getD 0 0 * 2 + j.getD 1 0) * 3 + j.getD 2 0 : Nat)

/-- An array of shape `[2, 0]`, whose fibers along the last axis are empty. -/
def e20 : NDArray Int := NDArray.ofArray [2, 0] #[] rfl

/-- `[[3, 1, 4], [1, 5, 9], [2, 6, 5]]`. -/
def c33 : NDArray Int := NDArray.ofArray [3, 3] #[3, 1, 4, 1, 5, 9, 2, 6, 5] rfl

/-- `[[1, 3, 5], [2, 4, 6]]`. -/
def v23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 3, 5, 2, 4, 6] rfl

/-- `[[1, 3, 5], [3, 5, 9]]`, whose columns have integer means. -/
def w23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 3, 5, 3, 5, 9] rfl

/-- A model of `FloatOps` on the integers, for the checks of `meanMask` and `varMask`, which use
`ofNat` only: the other functions are not used, and are the identity. -/
instance intFloatOps : FloatOps Int :=
  { abs := id, floor := id, ceil := id, trunc := id, round := id, isnan := fun _ => false,
    isinf := fun _ => false, isfinite := fun _ => true, floorDivide := fun x _ => x,
    remainder := fun x _ => x, pow := fun x _ => x, ofNat := fun n => n, sqrt := id, exp := id,
    expm1 := id, log := id, log1p := id, log2 := id, log10 := id, sin := id, cos := id, tan := id,
    asin := id, acos := id, atan := id, sinh := id, cosh := id, tanh := id, asinh := id,
    acosh := id, atanh := id, atan2 := fun x _ => x, hypot := fun x _ => x,
    copysign := fun x _ => x, nextafter := fun x _ => x, logaddexp := fun x _ => x,
    signbit := fun _ => false }

/-! ### Fibers -/

-- The fiber of `a23` over the column `1`.
example : (a23.fiber [true, false] rfl [1] (by decide)).toList = [2, 5] := by decide +kernel

-- The fiber of `b223` over the middle coordinate `1`: the axes `0` and `2` are reduced.
example : b223.fiber [true, false, true] rfl [1] (by decide) =
    NDArray.ofArray [2, 3] #[3, 4, 5, 9, 10, 11] rfl := by decide +kernel

/-! ### Reductions -/

example : (a23.reduce (·.toList.length) [false, true] rfl).toList = [3, 3] := by decide +kernel

-- All the axes, with `keepdims`.
example : a23.reduce (·.toList.foldl (· + ·) 0) [true, true] rfl true =
    NDArray.ofArray [1, 1] #[21] rfl := by decide +kernel

/-! ### Folds of the fibers -/

example : (a23.reduceFold (· + ·) 0 [true, false] rfl).toList = [5, 7, 9] := by decide +kernel
example : (a23.reduceFold (· * ·) 1 [false, true] rfl).toList = [6, 120] := by decide +kernel
example : a23.reduceFold (· - ·) 0 [true, true] rfl = NDArray.scalar (-21) := by decide +kernel

-- Axes `0` and `2`, which are not consecutive, folded in row-major order: the fibers are
-- `[0, 1, 2, 6, 7, 8]` and `[3, 4, 5, 9, 10, 11]`, read as numbers in base `2`.
example : (b223.reduceFold (fun acc x => 2 * acc + x) 0 [true, false, true] rfl).toList =
    [78, 267] := by decide +kernel

/-! ### Folds from the first entry -/

example : (a23.reduceFoldFirst max 0 [true, false] rfl).toList = [4, 5, 6] := by decide +kernel
example : (a23.reduceFoldFirst (· - ·) 0 [false, true] rfl).toList = [-4, -7] := by
  decide +kernel
example : (b223.reduceFoldFirst (· - ·) 0 [true, false, true] rfl).toList =
    [0 - 1 - 2 - 6 - 7 - 8, 3 - 4 - 5 - 9 - 10 - 11] := by decide +kernel

-- An empty fiber gives `init`.
example : (e20.reduceFoldFirst max 7 [false, true] rfl).toList = [7, 7] := by decide +kernel

/-! ### Positions of the best entries -/

example : (c33.reduceArgBest? Scalar.argmaxBetter (some 1)).map (·.toList) = some [2, 2, 1] := by
  decide +kernel
example : (c33.reduceArgBest? Scalar.argmaxBetter (some 0)).map (·.toList) = some [0, 2, 1] := by
  decide +kernel

-- Without an axis, the position in the row-major order of all the entries: the first minimum.
example : c33.reduceArgBest? Scalar.argminBetter = some (NDArray.scalar 1) := by decide +kernel

-- Empty fibers and an invalid axis.
example : e20.reduceArgBest? Scalar.argmaxBetter (some 1) = none := by decide +kernel
example : c33.reduceArgBest? Scalar.argmaxBetter (some 2) = none := by decide +kernel

/-! ### Maps -/

example : a23.mapInPlace (· * 2) = NDArray.ofArray [2, 3] #[2, 4, 6, 8, 10, 12] rfl := by
  decide +kernel

/-! ### Mean and variance -/

example : (v23.meanMask [false, true] rfl false).toList = [3, 4] := by decide +kernel
example : (v23.meanMask [true, false] rfl false).toList = [3 / 2, 7 / 2, 11 / 2] := by
  decide +kernel
example : v23.meanMask [true, true] rfl true = NDArray.ofArray [1, 1] #[21 / 6] rfl := by
  decide +kernel

-- With the correction `1`: the squared deviations `4 + 0 + 4`, divided by `3 - 1`.
example : (v23.varMask [false, true] rfl 1 false).toList = [4, 4] := by decide +kernel
-- The columns `[1, 3]`, `[3, 5]` and `[5, 9]`, with the correction `1`.
example : (w23.varMask [true, false] rfl 1 false).toList = [2, 2, 8] := by decide +kernel

/-! ### Cumulative folds -/

example : a23.cumulative (· + ·) 0 1 (by decide) =
    NDArray.ofArray [2, 3] #[1, 3, 6, 4, 9, 15] rfl := by decide +kernel
example : a23.cumulative (· + ·) 0 0 (by decide) =
    NDArray.ofArray [2, 3] #[1, 2, 3, 5, 7, 9] rfl := by decide +kernel

-- From the first entry, in order.
example : a23.cumulative (· - ·) 0 1 (by decide) =
    NDArray.ofArray [2, 3] #[1, -1, -4, 4, -1, -7] rfl := by decide +kernel

-- With `includeInitial`, the axis gets one more entry, `init`.
example : a23.cumulative (· + ·) 0 1 (by decide) true =
    NDArray.ofArray [2, 4] #[0, 1, 3, 6, 0, 4, 9, 15] rfl := by decide +kernel
example : b223.cumulative (· * ·) 1 1 (by decide) true =
    NDArray.ofArray [2, 3, 3] #[1, 1, 1, 0, 1, 2, 0, 4, 10, 1, 1, 1, 6, 7, 8, 54, 70, 88] rfl := by
  decide +kernel

end NumericTests.DecideReductions
