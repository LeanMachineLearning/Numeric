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
by `decide +kernel` on small integer arrays, as `NumericTests/Decide.lean` does.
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

/-! ### `kron` -/

-- A vector and a matrix: the shapes are padded to `[1, 2]` and `[2, 2]`.
example : NDArray.kron (NDArray.ofArray [2] #[1, -1] rfl : NDArray Int)
    (NDArray.ofArray [2, 2] #[1, 2, 3, 4] rfl) =
    NDArray.ofArray [2, 4] #[1, 2, -1, -2, 3, 4, -3, -4] rfl := by decide +kernel

example : NDArray.kron b32 c212 = NDArray.ofArray [2, 3, 4]
    #[1, 2, 0, 0, -1, -2, 2, 4, 3, 6, 1, 2, 3, 4, 0, 0, -3, -4, 6, 8, 9, 12, 3, 4] rfl := by
  decide +kernel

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

end NumericTests.DecideLinalg
