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

end NumericTests.DecideLinalg
