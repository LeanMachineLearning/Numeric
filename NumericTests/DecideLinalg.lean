/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of linear algebra and creation

The products and the creation functions whose code is a `*Impl` twin are specifications that the
kernel evaluates (`AGENTS.md`, "Specifications with a `@[csimp]` twin"). These checks evaluate them
by `decide +kernel` on small integer arrays, as `NumericTests/Decide.lean` does, then the exposed
compositions of them (`NumericTests/SpecReview/Linalg.lean`): `matmul?`, `tensordot?`, `dot?`,
`inner?`, `vecdot?`, `meshgrid`, `tril?`, ….

Some compositions evaluate only in part: the vector cases of `matmul?` go through `reshape?`,
`vdot?` through `ravel`, the 0-dimensional cases of `dot?` and `inner?` through `zipWith?`, none of
which is exposed; the length of `arange?` is computed with `Float.ceil`, which the kernel does not
evaluate.
-/

open Numeric

namespace NumericTests.DecideLinalg

/-- `[[1, 2, 3], [4, 5, 6]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl

/-- `[[1, 0], [-1, 2], [3, 1]]`. -/
def b32 : NDArray Int := NDArray.ofArray [3, 2] #[1, 0, -1, 2, 3, 1] rfl

/-- Two `1 × 2` matrices, `[[[1, 2]], [[3, 4]]]`. -/
def c212 : NDArray Int := NDArray.ofArray [2, 1, 2] #[1, 2, 3, 4] rfl

/-! ### Products: `matmulCore` -/

-- The product of two matrices.
example : NDArray.matmulCore a23 b32 [] [] [] 2 3 2 rfl rfl rfl =
    NDArray.ofArray [2, 2] #[8, 7, 17, 16] rfl := by decide +kernel

-- A stack of two `1 × 2` matrices by a `2 × 3` matrix, broadcast along the batch axis.
example : NDArray.matmulCore c212 (NDArray.ofArray [2, 3] #[1, 0, 2, 0, 1, 1] rfl) [2] [] [2] 1 2 3
    rfl rfl rfl = NDArray.ofArray [2, 1, 3] #[1, 2, 4, 3, 4, 10] rfl := by decide +kernel

/-! ### Contractions: `tensordotAxes?` and `vecdotCore?` -/

-- The axis `1` of `a23` with the axis `0` of `b32`: their matrix product.
example : NDArray.tensordotAxes? a23 b32 [1] [0] =
    some (NDArray.ofArray [2, 2] #[8, 7, 17, 16] rfl) := by decide +kernel

-- The axis `0` of `a23` with the axis `-1` of `b32`: the entry at `[l, i]` is
-- `a23[0, l] * b32[i, 0] + a23[1, l] * b32[i, 1]`.
example : NDArray.tensordotAxes? a23 b32 [0] [-1] =
    some (NDArray.ofArray [3, 3] #[1, 7, 7, 2, 8, 11, 3, 9, 15] rfl) := by decide +kernel

-- All the axes: the sum of the products of the entries.
example : NDArray.tensordotAxes? a23 a23 [0, 1] [0, 1] = some (NDArray.ofArray [] #[91] rfl) := by
  decide +kernel

-- Axes of different lengths, and a repeated axis: NumPy raises.
example : NDArray.tensordotAxes? a23 a23 [1] [0] = none := by decide +kernel
example : NDArray.tensordotAxes? a23 a23 [1, -1] [1, 1] = none := by decide +kernel

-- Each row of `a23` with itself.
example : NDArray.vecdotCore? a23 a23 = some (NDArray.ofArray [2] #[14, 77] rfl) := by
  decide +kernel

-- The rows of `a23` with a vector, broadcast.
example : NDArray.vecdotCore? a23 (NDArray.ofArray [3] #[1, 0, -1] rfl) =
    some (NDArray.ofArray [2] #[-2, -2] rfl) := by decide +kernel

-- Along the axis `0`, which has the length `2` in `a23` and `3` in `b32`: NumPy raises.
example : NDArray.vecdotCore? a23 b32 0 = none := by decide +kernel

/-! ### `kron` -/

-- A vector and a matrix: the shapes are padded to `[1, 2]` and `[2, 2]`.
example : NDArray.kron (NDArray.ofArray [2] #[1, -1] rfl : NDArray Int)
    (NDArray.ofArray [2, 2] #[1, 2, 3, 4] rfl) =
    NDArray.ofArray [2, 4] #[1, 2, -1, -2, 3, 4, -3, -4] rfl := by decide +kernel

example : NDArray.kron b32 c212 = NDArray.ofArray [2, 3, 4]
    #[1, 2, 0, 0, -1, -2, 2, 4, 3, 6, 1, 2, 3, 4, 0, 0, -3, -4, 6, 8, 9, 12, 3, 4] rfl := by
  decide +kernel

/-! ### `conjugate` -/

-- On a real type, `conjugate` returns the array.
example : a23.conjugate = a23 := by decide +kernel

example : (NDArray.ofArray [2] #[⟨1, 2⟩, ⟨3, -4⟩] rfl : NDArray (Complex Int)).conjugate =
    NDArray.ofArray [2] #[⟨1, -2⟩, ⟨3, 4⟩] rfl := by decide +kernel

/-! ### Creation

`geomspace?` is a specification too, but on `Float`, whose arithmetic the kernel does not evaluate.
The integer types run the same expressions: `linspace` on `Int64` divides with truncation. -/

-- `arange(3, 13, 2)`: the entries `3`, `5`, then `3 + i * (5 - 3)`.
example : NDArray.arangeFill (fun i => (i : Int)) 5 3 5 =
    NDArray.ofArray [5] #[3, 5, 7, 9, 11] rfl := by decide +kernel

example : NDArray.arangeFill castIdx 4 (-2 : Int64) 1 =
    NDArray.ofArray [4] #[-2, 1, 4, 7] rfl := by decide +kernel

-- With the endpoint, the step is `(10 - 0) / 5`, and the last entry is `stop`.
example : NDArray.linspace (0 : Int64) 10 6 = NDArray.ofArray [6] #[0, 2, 4, 6, 8, 10] rfl := by
  decide +kernel

-- Without the endpoint, the step is `(10 - 0) / 4`, truncated to `2`.
example : NDArray.linspace (0 : Int64) 10 4 false = NDArray.ofArray [4] #[0, 2, 4, 6] rfl := by
  decide +kernel

-- A zero step: the entries are `i / div * delta + start`.
example : NDArray.linspace (1 : Int64) 3 4 = NDArray.ofArray [4] #[1, 1, 1, 3] rfl := by
  decide +kernel

-- `meshgrid` spreads each input along one axis.
example : NDArray.spreadAlong (NDArray.ofArray [3] #[1, 2, 3] rfl : NDArray Int) [2, 3] 1
    (by decide) rfl = NDArray.ofArray [2, 3] #[1, 2, 3, 1, 2, 3] rfl := by decide +kernel

example : NDArray.spreadAlong (NDArray.ofArray [3] #[1, 2, 3] rfl : NDArray Int) [3, 2] 0
    (by decide) rfl = NDArray.ofArray [3, 2] #[1, 1, 2, 2, 3, 3] rfl := by decide +kernel

/-- `[[1, 2, 3], [4, 5, 6], [7, 8, 9]]`. -/
def a33 : NDArray Int := NDArray.ofArray [3, 3] #[1, 2, 3, 4, 5, 6, 7, 8, 9] rfl

example : a33.tril 0 (by decide) = NDArray.ofArray [3, 3] #[1, 0, 0, 4, 5, 0, 7, 8, 9] rfl := by
  decide +kernel

example : a33.triu 1 (by decide) = NDArray.ofArray [3, 3] #[0, 2, 3, 0, 0, 6, 0, 0, 0] rfl := by
  decide +kernel

-- Every matrix of a stack.
example : c212.tril (-1) (by decide) = NDArray.ofArray [2, 1, 2] #[0, 0, 0, 0] rfl := by
  decide +kernel

/-! ### Products and contractions -/

/-- `[1, 0, -1]`. -/
def v3 : NDArray Int := NDArray.ofArray [3] #[1, 0, -1] rfl

example : a23.matmul? b32 = some (NDArray.ofArray [2, 2] #[8, 7, 17, 16] rfl) := by decide +kernel

example : a23.matmul b32 = NDArray.ofArray [2, 2] #[8, 7, 17, 16] rfl := by decide +kernel

-- A stack of two `1 × 2` matrices by a `2 × 3` matrix, broadcast along the batch axis.
example : c212.matmul? (NDArray.ofArray [2, 3] #[1, 0, 2, 0, 1, 1] rfl) =
    some (NDArray.ofArray [2, 1, 3] #[1, 2, 4, 3, 4, 10] rfl) := by decide +kernel

-- The inner lengths `3` and `2` differ.
example : a23.matmul? a23 = none := by decide +kernel

example : a23.matmulND? b32 = some (NDArray.ofArray [2, 2] #[8, 7, 17, 16] rfl) := by
  decide +kernel

-- One axis: the matrix product.
example : a23.tensordot? b32 1 = some (NDArray.ofArray [2, 2] #[8, 7, 17, 16] rfl) := by
  decide +kernel

-- Two axes, the default: the sum of the products of the entries.
example : a23.tensordot a23 = NDArray.ofArray [] #[91] rfl := by decide +kernel

example : a23.tensordot? b32 2 = none := by decide +kernel

-- The axes `0, 1` of `a23` with the axes `1, 0` of `b32`: the trace of their matrix product.
example : a23.tensordotAxes! b32 [0, 1] [1, 0] = NDArray.ofArray [] #[24] rfl := by decide +kernel

example : a23.dot? b32 = some (NDArray.ofArray [2, 2] #[8, 7, 17, 16] rfl) := by decide +kernel

-- A matrix and a vector: the sum over the last axis of `a23` and the only axis of `v3`.
example : a23.dot? v3 = some (NDArray.ofArray [2] #[-2, -2] rfl) := by decide +kernel

-- The sums over the last axes: the products of the rows.
example : a23.inner? a23 = some (NDArray.ofArray [2, 2] #[14, 32, 32, 77] rfl) := by
  decide +kernel

example : a23.inner? b32 = none := by decide +kernel

example : a23.vecdot? a23 = some (NDArray.ofArray [2] #[14, 77] rfl) := by decide +kernel

example : a23.vecdot? v3 = some (NDArray.ofArray [2] #[-2, -2] rfl) := by decide +kernel

/-! ### Creation functions -/

example : (NDArray.identity 3 : NDArray Int) =
    NDArray.ofArray [3, 3] #[1, 0, 0, 0, 1, 0, 0, 0, 1] rfl := by decide +kernel

example : (NDArray.empty [2] : NDArray Int) = NDArray.ofArray [2] #[0, 0] rfl := by decide +kernel

example : a23.emptyLike = NDArray.ofArray [2, 3] #[0, 0, 0, 0, 0, 0] rfl := by decide +kernel

example : a23.zerosLike = NDArray.ofArray [2, 3] #[0, 0, 0, 0, 0, 0] rfl := by decide +kernel

example : a23.onesLike = NDArray.ofArray [2, 3] #[1, 1, 1, 1, 1, 1] rfl := by decide +kernel

-- The type of the entries is that of the value.
example : a23.fullLike (7 : Nat) = NDArray.ofArray [2, 3] #[7, 7, 7, 7, 7, 7] rfl := by
  decide +kernel

/-- `[1, 2]`. -/
def x2 : NDArray Int := NDArray.ofArray [2] #[1, 2] rfl

/-- `[3, 4, 5]`. -/
def y3 : NDArray Int := NDArray.ofArray [3] #[3, 4, 5] rfl

-- The indexing `xy` swaps the first two axes.
example : NDArray.meshgrid [x2, y3] = [NDArray.ofArray [3, 2] #[1, 2, 1, 2, 1, 2] rfl,
    NDArray.ofArray [3, 2] #[3, 3, 4, 4, 5, 5] rfl] := by decide +kernel

example : NDArray.meshgrid [x2, y3] .ij = [NDArray.ofArray [2, 3] #[1, 1, 1, 2, 2, 2] rfl,
    NDArray.ofArray [2, 3] #[3, 4, 5, 3, 4, 5] rfl] := by decide +kernel

example : a23.tril? = some (NDArray.ofArray [2, 3] #[1, 0, 0, 4, 5, 0] rfl) := by decide +kernel

example : a23.triu! 1 = NDArray.ofArray [2, 3] #[0, 2, 3, 0, 0, 6] rfl := by decide +kernel

-- A vector is broadcast to a square matrix.
example : y3.triu? = some (NDArray.ofArray [3, 3] #[3, 4, 5, 0, 4, 5, 0, 0, 5] rfl) := by
  decide +kernel

-- A 0-dimensional array has no matrix: NumPy raises.
example : (NDArray.scalar 1 : NDArray Int).tril? = none := by decide +kernel

-- `arange?` computes its length with floats (`arangeLengthInt?`), except for an empty range or a
-- zero step.
example : (NDArray.arange? 3 3 : Option (NDArray Int64)) = some (NDArray.ofArray [0] #[] rfl) := by
  decide +kernel

example : (NDArray.arange? 3 7 0 : Option (NDArray Int64)) = none := by decide +kernel

example : (NDArray.arangeFloat? 3 7 0 : Option (NDArray Float)) = none := by decide +kernel

end NumericTests.DecideLinalg
