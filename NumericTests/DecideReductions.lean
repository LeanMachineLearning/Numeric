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
their code reads in place, and along other axes, which it gathers. The operations of the array API
(`prod`, `max?`, `argmax`, `mean`, `cumulativeSum?`, the typed and the NaN-ignoring versions, …)
are compositions of these specifications, exposed so that the kernel evaluates them too.
`NumericTests/SpecReview/Reductions.lean` lists them.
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

/-! ### Reductions along the axes of the array API -/

/-- `[[true, false, true], [true, true, true]]`. -/
def t23 : NDArray Bool := NDArray.ofArray [2, 3] #[true, false, true, true, true, true] rfl

-- A negative axis counts from the end.
example : (a23.reduceAxes (·.toList.length) (some [-1])).toList = [3, 3] := by decide +kernel
example : (a23.reduceAxesFold (· - ·) 0 (some [0])).toList = [-5, -7, -9] := by decide +kernel

example : (a23.prod (some [1])).toList = [6, 120] := by decide +kernel
example : a23.prod = NDArray.scalar 720 := by decide +kernel
-- Axes `0` and `2`, with `keepdims`.
example : b223.prod (some [0, 2]) true = NDArray.ofArray [1, 2, 1] #[0, 59400] rfl := by
  decide +kernel
example : (a23.prodMap (fun x => 2 * x) (some [1])).toList = [48, 960] := by decide +kernel
-- A repeated axis.
example : a23.prodMap? (fun x : Int => x) (some [0, -2]) = none := by decide +kernel

example : (t23.all (some [0])).toList = [true, false, true] := by decide +kernel
example : t23.all = NDArray.scalar false := by decide +kernel
example : (t23.any (some [1])).toList = [true, true] := by decide +kernel

example : (a23.sum? (some [0])).map (·.toList) = some [5, 7, 9] := by decide +kernel
example : a23.sum? (some [0, -2]) = none := by decide +kernel
example : (a23.sumMap? (fun x => x * x) (some [1])).map (·.toList) = some [14, 77] := by
  decide +kernel
example : a23.sumMap? (fun x : Int => x) (some [2]) = none := by decide +kernel

/-! ### Maximum and minimum -/

example : (c33.max? (some [0])).map (·.toList) = some [3, 6, 9] := by decide +kernel
example : c33.min? = some (NDArray.scalar 1) := by decide +kernel
example : (c33.max (some [1])).toList = [4, 9, 6] := by decide +kernel
example : c33.min (some [-1]) true = NDArray.ofArray [3, 1] #[1, 1, 2] rfl := by decide +kernel

-- Empty fibers fail; a reduction along a nonempty axis of an empty array is empty.
example : e20.max? (some [1]) = none := by decide +kernel
example : (e20.min? (some [0])).map (·.shape) = some [0] := by decide +kernel

/-! ### Positions of the maximum and of the minimum -/

example : (c33.argmax (some 1)).toList = [2, 2, 1] := by decide +kernel
example : (c33.argmin (some 0)).toList = [1, 0, 0] := by decide +kernel
example : c33.argmin = NDArray.scalar 1 := by decide +kernel
example : (c33.argmax (some (-1)) true).shape = [3, 1] := by decide +kernel
example : c33.argmin? (some (-3)) = none := by decide +kernel

-- A 0-dimensional array counts as a 1-dimensional one for the axis.
example : (NDArray.scalar (5 : Int)).argmax? (some 0) = some (NDArray.scalar 0) := by
  decide +kernel

/-! ### Mean and variance along the axes of the array API -/

example : (v23.mean (some [-1])).toList = [3, 4] := by decide +kernel
example : v23.mean = NDArray.scalar (21 / 6) := by decide +kernel
example : (v23.var (some [1]) 1).toList = [4, 4] := by decide +kernel
-- The columns `[1, 3]`, `[3, 5]` and `[5, 9]`, without and with the correction `1`.
example : (w23.var (some [0])).toList = [1, 1, 4] := by decide +kernel
example : (w23.var (some [0]) 1).toList = [2, 2, 8] := by decide +kernel

/-! ### Cumulative sums and products along an axis -/

example : a23.cumulativeSum 1 (by decide) = NDArray.ofArray [2, 3] #[1, 3, 6, 4, 9, 15] rfl := by
  decide +kernel
example : a23.cumulativeProd 0 (by decide) true =
    NDArray.ofArray [3, 3] #[1, 1, 1, 1, 2, 3, 4, 10, 18] rfl := by decide +kernel
example : (a23.cumulativeSum? (some (-1))).map (·.toList) = some [1, 3, 6, 4, 9, 15] := by
  decide +kernel
example : (a23.cumulativeSumMap (fun x => x * x) 1 (by decide)).toList = [1, 5, 14, 16, 41, 77] := by
  decide +kernel
example : (a23.cumulativeProdMap? (fun x => x + 1) (some 0)).map (·.toList) =
    some [2, 3, 4, 10, 18, 28] := by decide +kernel

-- Without an axis, the array must have at most one axis; the axis must be in range.
example : a23.cumulativeSum? = none := by decide +kernel
example : a23.cumulativeProd? (some 2) = none := by decide +kernel

-- A 0-dimensional array is made 1-dimensional (`atLeast1d`).
example : (NDArray.scalar (5 : Int)).cumulativeSum? = some (NDArray.ofArray [1] #[5] rfl) := by
  decide +kernel
example : (NDArray.scalar (5 : Int)).cumulativeProd? none true =
    some (NDArray.ofArray [2] #[1, 5] rfl) := by decide +kernel

/-! ### Sums and products in another type -/

/-- A cast of booleans to the integers, for the checks of `sumAs` and the other functions with a
type argument: `true` is `1`, as in NumPy. -/
instance : AsType Bool Int := ⟨fun b => if b then 1 else 0⟩

example : (t23.sumAs Int (some [0])).toList = [2, 1, 2] := by decide +kernel
example : t23.sumAs Int = NDArray.scalar 5 := by decide +kernel
example : t23.sumAs? Int (some [2]) = none := by decide +kernel
example : (t23.prodAs Int (some [1])).toList = [0, 1] := by decide +kernel
example : t23.prodAs? Int (some [0, 1]) = some (NDArray.scalar 0) := by decide +kernel
example : (t23.cumulativeSumAs Int 1 (by decide)).toList = [1, 1, 2, 1, 2, 3] := by decide +kernel
example : (t23.cumulativeProdAs Int 0 (by decide) true).toList = [1, 1, 1, 1, 0, 1, 1, 0, 1] := by
  decide +kernel
example : (t23.cumulativeSumAs? Int (some 0)).map (·.toList) = some [1, 0, 1, 2, 1, 2] := by
  decide +kernel
example : (t23.cumulativeProdAs? Int (some 1)).map (·.toList) = some [1, 0, 0, 1, 1, 1] := by
  decide +kernel

/-! ### Statistics that ignore NaNs -/

/-- A model of NaNs on the integers, for the checks of the statistics that ignore NaNs: the
negative integers are NaNs. It is faithful to the floats on the comparisons of a number (a
nonnegative integer) with a NaN that `fmaxEntry` makes, and on those of `fminEntry` when a fiber
does not start with a NaN. -/
instance : HasNaN Int := ⟨fun x => decide (x < 0)⟩

/-- `nanTo v` replaces the NaNs of the model by `-100` for `v = -∞` and by `100` for `v = +∞`. -/
instance : NanTo Int := ⟨fun v x => if x < 0 then (if v < 0 then -100 else 100) else x⟩

/-- NumPy's `nanmean` in the model: the sum of the nonnegative entries divided by their number. -/
instance : NanMeanOps Int Int :=
  ⟨fun xs => (xs.filter (0 ≤ ·)).foldl (· + ·) 0 / (xs.countP (0 ≤ ·) : Nat)⟩

/-- `[[1, NaN, 3], [NaN, NaN, 6]]` in the model of NaNs. -/
def n23 : NDArray Int := NDArray.ofArray [2, 3] #[1, -1, 3, -2, -5, 6] rfl

-- A fiber of NaNs gives NaN.
example : (n23.nanmax? (some [0])).map (·.toList) = some [1, -1, 6] := by decide +kernel
example : (n23.nanmax? (some [1])).map (·.toList) = some [3, 6] := by decide +kernel
example : (n23.nanmin? (some [0])).map (·.toList) = some [1, -1, 3] := by decide +kernel
example : n23.nanmax? (some [1, 1]) = none := by decide +kernel

example : (n23.nanargmax? (some 1)).map (·.toList) = some [2, 2] := by decide +kernel
example : (n23.nanargmin? (some 1)).map (·.toList) = some [0, 2] := by decide +kernel
-- A fiber of NaNs fails, as in NumPy; so does a 0-dimensional NaN.
example : n23.nanargmax? (some 0) = none := by decide +kernel
example : (NDArray.scalar (-1 : Int)).nanargmin? = none := by decide +kernel

example : (n23.nanmean? (some [1])).map (·.toList) = some [2, 6] := by decide +kernel
example : n23.nanmean? (some [2]) = none := by decide +kernel

end NumericTests.DecideReductions
