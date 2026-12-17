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

end NumericTests.DecideReductions
