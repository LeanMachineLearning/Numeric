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
file are built on it: `ofArray`, `full`, `eye`, `map`, `mapSame`, `zipWithSameShape`,
`zipWithSameShapeSame`, `broadcastTo`, `broadcastIfNeeded`, `zipWith`, `zipWithSame`, `zipWith3`,
`diffStep` and `diffWith?`. The checks evaluate them by `decide +kernel` on small integer arrays.

The compositions of these specifications that `NumericTests/SpecReview/Zips.lean` lists are
exposed, so the kernel evaluates them too: the creation functions, the `?` and `!` versions of the
zips, the arithmetic operators, the elementwise functions (on `Int`, `Int8`, `Bool` and `Complex Int`
entries, whose scalar operations reduce in the kernel), `diff?`, `broadcastArrays?` and `astype`.

Plain `decide`, which first evaluates in the elaborator, works too on small arrays (the last
section): the elaborator unfolds the structural fold of `ofFn`, where it did not unfold the
well-founded loop of `Storage.ofFn`. On larger arrays it exceeds the maximal recursion depth.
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

/-! ### Creation -/

example : (NDArray.eye 2 3 : NDArray Int).toList = [1, 0, 0, 0, 1, 0] := by decide +kernel

-- The diagonal below the main one.
example : (NDArray.eye 3 3 (-1) : NDArray Int).toList = [0, 0, 0, 1, 0, 0, 0, 1, 0] := by
  decide +kernel

example : (NDArray.zeros [2, 2] : NDArray Int).toList = [0, 0, 0, 0] := by decide +kernel

example : (NDArray.ones [3] : NDArray Int).toList = [1, 1, 1] := by decide +kernel

example : NDArray.ofArray? [2, 2] #[(1 : Int), 2, 3, 4] =
    some (NDArray.ofArray [2, 2] #[1, 2, 3, 4] rfl) := by decide +kernel

example : NDArray.ofArray? [2, 2] #[(1 : Int), 2, 3] = none := by decide +kernel

example : NDArray.ofList1 [(1 : Int), 2, 3] = NDArray.ofArray [3] #[1, 2, 3] rfl := by
  decide +kernel

/-! ### The `?` and `!` versions of the zips, and the operators -/

example : r3.broadcastTo? [2, 3] = some (NDArray.ofArray [2, 3] #[10, 20, 30, 10, 20, 30] rfl) := by
  decide +kernel

example : r3.broadcastTo? [2, 2] = none := by decide +kernel

example : NDArray.zipWith? (· + ·) a23 r3 =
    some (NDArray.ofArray [2, 3] #[11, 22, 33, 14, 25, 36] rfl) := by decide +kernel

-- Shapes that do not broadcast together.
example : NDArray.zipWith? (· + ·) a23 (NDArray.ofList1 [1, 2]) = none := by decide +kernel

example : NDArray.zipWith! (fun x y => decide (x < y)) a23 (NDArray.scalar 3) =
    NDArray.ofArray [2, 3] #[true, true, false, false, false, false] rfl := by decide +kernel

example : NDArray.zipWithSame? (· - ·) a23 c21 =
    some (NDArray.ofArray [2, 3] #[-99, -98, -97, -196, -195, -194] rfl) := by decide +kernel

example : NDArray.zipWithSame! (· * ·) c21 r3 =
    NDArray.ofArray [2, 3] #[1000, 2000, 3000, 2000, 4000, 6000] rfl := by decide +kernel

example : NDArray.zipWith3? (fun x y z => x + y + z) a23 r3 c21 =
    some (NDArray.ofArray [2, 3] #[111, 122, 133, 214, 225, 236] rfl) := by decide +kernel

example : a23 + r3 = NDArray.ofArray [2, 3] #[11, 22, 33, 14, 25, 36] rfl := by decide +kernel

-- A numeral is a 0-dimensional array.
example : a23 + 1 = NDArray.ofArray [2, 3] #[2, 3, 4, 5, 6, 7] rfl := by decide +kernel

example : c21 * r3 - a23 = NDArray.ofArray [2, 3] #[999, 1998, 2997, 1996, 3995, 5994] rfl := by
  decide +kernel

example : -a23 = NDArray.ofArray [2, 3] #[-1, -2, -3, -4, -5, -6] rfl := by decide +kernel

/-! ### Elementwise functions -/

/-- `[-128, -3, 0, 5]` as `int8`. -/
def i8 : NDArray Int8 := NDArray.ofList1 [-128, -3, 0, 5]

/-- `[true, true, false, false]`. -/
def b4 : NDArray Bool := NDArray.ofList1 [true, true, false, false]

/-- `[true, false, true, false]`. -/
def b4' : NDArray Bool := NDArray.ofList1 [true, false, true, false]

/-- `[1 + 2i, 3 - 4i]`. -/
def z2 : NDArray (Complex Int) := NDArray.ofList1 [⟨1, 2⟩, ⟨3, -4⟩]

-- The absolute value of the smallest `int8` is itself, as in NumPy.
example : i8.abs = NDArray.ofList1 [-128, 3, 0, 5] := by decide +kernel

example : a23.square = NDArray.ofArray [2, 3] #[1, 4, 9, 16, 25, 36] rfl := by decide +kernel

example : (a23 - 3).sign = NDArray.ofArray [2, 3] #[-1, -1, 0, 1, 1, 1] rfl := by decide +kernel

example : a23.positive = a23 := by decide +kernel

example : i8.isnan = NDArray.ofList1 [false, false, false, false] := by decide +kernel

-- Python's `//` and `%`, and `0` for a zero divisor, as in NumPy.
example : i8.floorDivide (NDArray.scalar 2) = NDArray.ofList1 [-64, -2, 0, 2] := by decide +kernel

example : i8.remainder (NDArray.scalar 3) = NDArray.ofList1 [1, 0, 0, 2] := by decide +kernel

example : i8.floorDivide (NDArray.scalar 0) = NDArray.ofList1 [0, 0, 0, 0] := by decide +kernel

-- The power wraps around.
example : i8.pow (NDArray.scalar 2) = NDArray.ofList1 [0, 9, 0, 25] := by decide +kernel

example : i8.bitwiseLeftShift (NDArray.scalar 1) = NDArray.ofList1 [0, -6, 0, 10] := by
  decide +kernel

example : a23.maximum (NDArray.scalar 3) = NDArray.ofArray [2, 3] #[3, 3, 3, 4, 5, 6] rfl := by
  decide +kernel

example : a23.equal r3 = NDArray.full [2, 3] false := by decide +kernel

example : a23.greaterEqual (NDArray.scalar 4) =
    NDArray.ofArray [2, 3] #[false, false, false, true, true, true] rfl := by decide +kernel

example : b4.logicalAnd b4' = NDArray.ofList1 [true, false, false, false] := by decide +kernel

example : b4.logicalXor b4' = NDArray.ofList1 [false, true, true, false] := by decide +kernel

example : b4.logicalNot = NDArray.ofList1 [false, false, true, true] := by decide +kernel

example : b4.bitwiseOr b4' = NDArray.ofList1 [true, true, true, false] := by decide +kernel

example : z2.real = NDArray.ofList1 [1, 3] := by decide +kernel

example : z2.imag = NDArray.ofList1 [2, -4] := by decide +kernel

example : z2.conj = NDArray.ofList1 [⟨1, -2⟩, ⟨3, 4⟩] := by decide +kernel

-- NumPy's `where(a23 < 3, a23, r3)`.
example : NDArray.where (a23.less (NDArray.scalar 3)) a23 r3 =
    NDArray.ofArray [2, 3] #[1, 2, 30, 10, 20, 30] rfl := by decide +kernel

example : a23.clip (NDArray.scalar 2) (NDArray.scalar 4) =
    NDArray.ofArray [2, 3] #[2, 2, 3, 4, 4, 4] rfl := by decide +kernel

/-! ### `diff?` and `broadcastArrays?` -/

example : a23.diff? = some (NDArray.ofArray [2, 2] #[1, 1, 1, 1] rfl) := by decide +kernel

example : a23.diff? 1 0 = some (NDArray.ofArray [1, 3] #[3, 3, 3] rfl) := by decide +kernel

-- A 0-dimensional `prepend` is broadcast to one entry along the axis.
example : a23.diff? 1 (-1) (some (NDArray.scalar 0)) =
    some (NDArray.ofArray [2, 3] #[1, 1, 1, 4, 1, 1] rfl) := by decide +kernel

-- Second differences, with an `append`.
example : a23.diff? 2 (-1) none (some (NDArray.scalar 10)) =
    some (NDArray.ofArray [2, 2] #[0, 6, 0, 3] rfl) := by decide +kernel

-- An axis out of range, and an `append` that does not concatenate with `a23`.
example : a23.diff? 1 2 = none := by decide +kernel

example : a23.diff? 1 (-1) none (some r3) = none := by decide +kernel

example : a23.diff! = NDArray.ofArray [2, 2] #[1, 1, 1, 1] rfl := by decide +kernel

example : NDArray.broadcastArrays? [c21, r3] = some [
    NDArray.ofArray [2, 3] #[100, 100, 100, 200, 200, 200] rfl,
    NDArray.ofArray [2, 3] #[10, 20, 30, 10, 20, 30] rfl] := by decide +kernel

example : NDArray.broadcastArrays? [a23, NDArray.ofList1 [1, 2]] = none := by decide +kernel

/-! ### Casts -/

example : i8.astype Int16 = NDArray.ofList1 [-128, -3, 0, 5] := by decide +kernel

-- Between integer types, the value modulo `2 ^ bits`.
example : i8.astype UInt8 = NDArray.ofList1 [128, 253, 0, 5] := by decide +kernel

example : i8.astype Bool = NDArray.ofList1 [true, true, false, true] := by decide +kernel

/-! ### Plain `decide` -/

example : a23.map (· * 2) = NDArray.ofArray [2, 3] #[2, 4, 6, 8, 10, 12] rfl := by decide

example : NDArray.zipWith (· + ·) c21 r3 [2, 3] (by decide) =
    NDArray.ofArray [2, 3] #[110, 120, 130, 210, 220, 230] rfl := by decide

example : NDArray.diffStep (· - ·) a23 1 (by decide) = NDArray.ofArray [2, 2] #[1, 1, 1, 1] rfl := by
  decide

example : (NDArray.eye 2 3 : NDArray Int) = NDArray.ofArray [2, 3] #[1, 0, 0, 0, 1, 0] rfl := by
  decide

example : a23 + r3 = NDArray.ofArray [2, 3] #[11, 22, 33, 14, 25, 36] rfl := by decide

end NumericTests.DecideZips
