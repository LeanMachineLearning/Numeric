/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications

An operation whose code is a `*Impl` twin is defined by a specification that the kernel can
evaluate (`AGENTS.md`, "Specifications as definitions"). These checks evaluate specifications on
small integer arrays, so that a change that makes one irreducible fails here: a well-founded
recursion, a definition that is not exposed, or a core definition that is not exposed (`Nat.fold`,
`List.mergeSort`).

This file is a `module`, as the files of users are: the kernel then unfolds only the exposed
definitions of other modules. The checks use `decide +kernel`, which checks the proposition in the
kernel directly; since `ofFn` became a fold over `List.finRange`, plain `decide` works too on small
arrays. The other `NumericTests/Decide*.lean` files do the same for each family of operations.
-/

open Numeric

namespace NumericTests.Decide

/-- `[[1, 2, 3], [4, 5, 6]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl

/-- `[[[0, 1, 2]], [[3, 4, 5]]]`, of shape `[2, 1, 3]`. -/
def b213 : NDArray Nat := NDArray.ofArray [2, 1, 3] #[0, 1, 2, 3, 4, 5] rfl

/-! ### Gathers: `transpose` and `permuteDims` -/

example : a23.transpose = NDArray.ofArray [3, 2] #[1, 4, 2, 5, 3, 6] rfl := by decide +kernel

-- Axis `k` of the result is axis `p[k]` of `b213`.
example : b213.permuteDims [2, 0, 1] (by decide) =
    NDArray.ofArray [3, 2, 1] #[0, 3, 1, 4, 2, 5] rfl := by decide +kernel

/-! ### Scatters: `setIndex`

`setIndex?` does not evaluate yet: `resolveItems` now recurses structurally, but the compositions
it goes through (`flatten`, `concat?`, `moveaxis?`, `broadcastTo?`, …) are not all exposed. -/

/-- The resolved index `[1, ::2]` selects positions inside `a23`. -/
theorem valid_index_one_step_two : AxisSel.Valid [.index 1, .range 0 2 2] a23.shape :=
  ⟨by decide, fun _ _ => ⟨by lia, by lia⟩, trivial⟩

-- `a23[1, ::2] = [7, 8]`.
example : a23.setIndex [.index 1, .range 0 2 2] valid_index_one_step_two
    (NDArray.ofArray [2] #[7, 8] rfl) (by decide) =
    NDArray.ofArray [2, 3] #[1, 2, 3, 7, 5, 8] rfl := by decide +kernel

/-! ### Lanes: `sortBy` -/

example : (NDArray.ofArray [4] #[3, -1, 2, 0] rfl : NDArray Int).sortBy (fun x y => decide (x ≤ y))
    0 (by decide) = NDArray.ofArray [4] #[-1, 0, 2, 3] rfl := by decide +kernel

-- Every row of a `2 × 4` array.
example : (NDArray.ofArray [2, 4] #[3, 1, 4, 1, 5, 9, 2, 6] rfl : NDArray Int).sortBy
    (fun x y => decide (x ≤ y)) 1 (by decide) =
    NDArray.ofArray [2, 4] #[1, 1, 3, 4, 2, 5, 6, 9] rfl := by decide +kernel

-- Every column, in descending order.
example : a23.sortBy (fun x y => decide (y ≤ x)) 0 (by decide) =
    NDArray.ofArray [2, 3] #[4, 5, 6, 1, 2, 3] rfl := by decide +kernel

end NumericTests.Decide
