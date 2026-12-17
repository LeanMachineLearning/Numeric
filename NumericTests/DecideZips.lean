/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of maps, zips and broadcasting

`NDArray.ofFn` is a specification: it pushes the entries in row-major order by a fold over
`List.finRange`, a structural recursion, and its code is `ofFnImpl`. The specifications of this
file are built on it: `ofArray`, `full`, `map`, `mapSame`, `zipWithSameShape`,
`zipWithSameShapeSame`, `broadcastTo`, `broadcastIfNeeded`, `zipWith`, `zipWithSame`, `zipWith3`,
`diffStep` and `diffWith?`. The checks evaluate them by `decide +kernel` on small integer arrays.

Plain `decide`, which first evaluates in the elaborator, works too on small arrays (the last
section): the elaborator unfolds the structural fold of `ofFn`, where it did not unfold the
well-founded loop of `Storage.ofFn`. On larger arrays it exceeds the maximal recursion depth.

`diffWith?` with `n ≠ 0` concatenates `prepend`, `a` and `append` with `concat`, which the kernel
does not unfold from another module yet; the checks evaluate `diffStep` and `diffIter` instead.
The wrappers `zipWith!`, `zipWithSame!`, the arithmetic operators and the elementwise functions
are not exposed, so they do not evaluate either.
-/

open Numeric

namespace NumericTests.DecideZips

/-- `[[1, 2, 3], [4, 5, 6]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl

/-- `[10, 20, 30]`, which broadcasts along the rows of `a23`. -/
def r3 : NDArray Int := NDArray.ofArray [3] #[10, 20, 30] rfl

/-- `[[100], [200]]`, which broadcasts along the columns of `a23`. -/
def c21 : NDArray Int := NDArray.ofArray [2, 1] #[100, 200] rfl

/-- The 0-dimensional array `7`. -/
def s7 : NDArray Int := NDArray.scalar 7

/-! ### Building arrays: `ofFn`, `ofArray`, `full` -/

example : (NDArray.ofFn [2, 3] fun j _ => ((j.getD 0 0 : Int) * 10 + j.getD 1 0)).toList =
    [0, 1, 2, 10, 11, 12] := by decide +kernel

example : a23.toList = [1, 2, 3, 4, 5, 6] := by decide +kernel

example : (NDArray.full [2, 2] (5 : Int)) = NDArray.ofArray [2, 2] #[5, 5, 5, 5] rfl := by
  decide +kernel

-- An array with no entry.
example : (NDArray.full [2, 0] (5 : Int)).toList = [] := by decide +kernel

/-! ### Maps -/

example : a23.map (fun x => x * x) = NDArray.ofArray [2, 3] #[1, 4, 9, 16, 25, 36] rfl := by
  decide +kernel

-- A map to another type.
example : (a23.map fun x => decide (2 < x)).toList = [false, false, true, true, true, true] := by
  decide +kernel

example : a23.mapSame (fun x => -x) = NDArray.ofArray [2, 3] #[-1, -2, -3, -4, -5, -6] rfl := by
  decide +kernel

/-! ### Zips of arrays of the same shape -/

example : NDArray.zipWithSameShape (fun x y => x * 10 + y) a23 a23 rfl =
    NDArray.ofArray [2, 3] #[11, 22, 33, 44, 55, 66] rfl := by decide +kernel

example : NDArray.zipWithSameShapeSame (fun x y => x - y) a23 (a23.map (· * 2)) rfl =
    NDArray.ofArray [2, 3] #[-1, -2, -3, -4, -5, -6] rfl := by decide +kernel

/-! ### Broadcasting -/

example : r3.broadcastTo [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[10, 20, 30, 10, 20, 30] rfl := by decide +kernel

example : c21.broadcastIfNeeded [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[100, 100, 100, 200, 200, 200] rfl := by decide +kernel

-- `a23` already has the shape.
example : a23.broadcastIfNeeded [2, 3] (by decide) = a23 := by decide +kernel

-- A row and a matrix.
example : NDArray.zipWith (· + ·) a23 r3 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[11, 22, 33, 14, 25, 36] rfl := by decide +kernel

-- A column and a row: neither has the shape of the result.
example : NDArray.zipWith (fun x y => x - y) c21 r3 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[90, 80, 70, 190, 180, 170] rfl := by decide +kernel

-- A 0-dimensional array and a matrix, and two 0-dimensional arrays.
example : NDArray.zipWith (· * ·) s7 a23 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[7, 14, 21, 28, 35, 42] rfl := by decide +kernel

example : (NDArray.zipWith (· * ·) s7 s7 [] (by decide)).toList = [49] := by decide +kernel

example : NDArray.zipWithSame (fun x y => x - y) a23 c21 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[-99, -98, -97, -196, -195, -194] rfl := by decide +kernel

example : NDArray.zipWithSame (fun x y => x - y) c21 a23 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[99, 98, 97, 196, 195, 194] rfl := by decide +kernel

/-! ### Three arrays -/

/-- `[[true], [false]]`. -/
def m21 : NDArray Bool := NDArray.ofArray [2, 1] #[true, false] rfl

-- NumPy's `where(m21, a23, r3)`.
example : NDArray.zipWith3 (fun c x y => if c then x else y) m21 a23 r3 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[1, 2, 3, 10, 20, 30] rfl := by decide +kernel

/-! ### Differences -/

example : NDArray.diffStep (· - ·) a23 1 (by decide) = NDArray.ofArray [2, 2] #[1, 1, 1, 1] rfl := by
  decide +kernel

example : NDArray.diffStep (· - ·) a23 0 (by decide) = NDArray.ofArray [1, 3] #[3, 3, 3] rfl := by
  decide +kernel

-- Second differences of the squares.
example : NDArray.diffIter (· - ·) 2 (NDArray.ofArray [5] #[0, 1, 4, 9, 16] rfl : NDArray Int) 0
    (by decide) = NDArray.ofArray [3] #[2, 2, 2] rfl := by decide +kernel

example : NDArray.diffWith? (· - ·) a23 0 = some a23 := by decide +kernel

/-! ### Plain `decide` -/

example : a23.map (· * 2) = NDArray.ofArray [2, 3] #[2, 4, 6, 8, 10, 12] rfl := by decide

example : NDArray.zipWith (· + ·) c21 r3 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[110, 120, 130, 210, 220, 230] rfl := by decide

example : NDArray.diffStep (· - ·) a23 1 (by decide) = NDArray.ofArray [2, 2] #[1, 1, 1, 1] rfl := by
  decide

end NumericTests.DecideZips
