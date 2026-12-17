/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of indexing and assignment

The specifications of the indexing and assignment operations whose code is a `*Impl` twin
(`AGENTS.md`, "Specifications with a `@[csimp]` twin"), evaluated by `decide +kernel` on small
integer arrays, as in `NumericTests/Decide.lean`; and the resolution of NumPy's index items
(`resolveIndex`), which the compositions `index?`, `setIndex?` and `fillIndex?` use.
-/

open Numeric

namespace NumericTests.DecideIndexing

/-- `[[1, 2, 3], [4, 5, 6]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl

/-! ### Resolving basic indices -/

-- `[1, ::2]` against the shape `[2, 3]`: the trailing axis is a full slice.
example : (resolveIndex [.int 1, .slice { step := some 2 }] [2, 3]).toBool = true := by
  decide +kernel
-- `[..., -1]` expands the ellipsis.
example : (resolveIndex [.ellipsis, .int (-1)] [2, 3]).toBool = true := by decide +kernel
-- Errors: an index out of range, two ellipses, too many items.
example : (resolveIndex [.int 2] [2, 3]).toBool = false := by decide +kernel
example : (resolveIndex [.ellipsis, .ellipsis] [2, 3]).toBool = false := by decide +kernel
example : (resolveIndex [.int 0, .int 0, .int 0] [2, 3]).toBool = false := by decide +kernel

/-! ### Basic indexing and assignment on a resolved index -/

/-- The resolved index `[1, ::2]` selects positions inside `a23`. -/
theorem valid_index_one_step_two : AxisSel.Valid [.index 1, .range 0 2 2] a23.shape :=
  ⟨by decide, fun _ _ => ⟨by lia, by lia⟩, trivial⟩

-- `a23[1, ::2]`.
example : a23.index [.index 1, .range 0 2 2] valid_index_one_step_two =
    NDArray.ofArray [2] #[4, 6] rfl := by decide +kernel

-- `a23[1, ::2] = 0`.
example : a23.fillIndex [.index 1, .range 0 2 2] valid_index_one_step_two 0 =
    NDArray.ofArray [2, 3] #[1, 2, 3, 0, 5, 0] rfl := by decide +kernel

end NumericTests.DecideIndexing
