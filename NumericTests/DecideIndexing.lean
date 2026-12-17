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

-- `a23[:, :]` selects every entry in place.
example : a23.index [.range 0 1 2, .range 0 1 3] ⟨fun _ _ => ⟨by lia, by lia⟩,
    fun _ _ => ⟨by lia, by lia⟩, trivial⟩ = a23 := by decide +kernel

/-! ### Advanced indexing: `take`, `takeAlongAxis` and boolean masks -/

-- `take(a23, [[2, -3]], axis=1)` and `take(a23, [1, 1, 0], axis=0)`.
example : a23.take (NDArray.ofArray [1, 2] #[2, -3] rfl) 1 (by decide) (by decide +kernel) =
    NDArray.ofArray [2, 1, 2] #[3, 1, 6, 4] rfl := by decide +kernel
example : a23.take (NDArray.ofArray [3] #[1, 1, 0] rfl) 0 (by decide) (by decide +kernel) =
    NDArray.ofArray [3, 3] #[4, 5, 6, 4, 5, 6, 1, 2, 3] rfl := by decide +kernel

-- The check of the indices: `-3 ≤ x < 3` for every entry.
example : allIn #[2, -3, 0] (-3) 3 = true := by decide +kernel
example : allIn #[2, 3] (-3) 3 = false := by decide +kernel

/-- `[[0, 2, 1], [-1, 0, 0]]`: indices along the last axis of `a23`, negative ones counting from the
end. -/
def i23 : NDArray Int := NDArray.ofArray [2, 3] #[0, 2, 1, -1, 0, 0] rfl

-- `take_along_axis(a23, i23, axis=1)`, without broadcasting.
example : a23.takeAlongAxis i23 1 [2, 1] (by decide) (by decide) (by decide) (by decide +kernel) =
    NDArray.ofArray [2, 3] #[1, 3, 2, 6, 4, 4] rfl := by decide +kernel

-- `take_along_axis(a23, [[1], [0]], axis=1)`.
example : a23.takeAlongAxis (NDArray.ofArray [2, 1] #[1, 0] rfl) 1 [2, 1] (by decide) (by decide)
    (by decide) (by decide +kernel) = NDArray.ofArray [2, 1] #[2, 4] rfl := by decide +kernel

/-- `[[true, false, true], [false, true, false]]`. -/
def m23 : NDArray Bool := NDArray.ofArray [2, 3] #[true, false, true, false, true, false] rfl

/-- `[false, true]`: a mask of the first axis of `a23`. -/
def m2 : NDArray Bool := NDArray.ofArray [2] #[false, true] rfl

example : m23.maskPositions = #[0, 2, 4] := by decide +kernel

-- `a23[m23]` and `a23[m2]`.
example : a23.maskIndex m23 (by decide) = NDArray.ofArray [3] #[1, 3, 5] rfl := by decide +kernel
example : a23.maskIndex m2 (by decide) = NDArray.ofArray [1, 3] #[4, 5, 6] rfl := by decide +kernel

-- `a23[m23] = [7, 8, 9]`, through the positions of the true entries.
example : a23.setMaskBy m23 (by decide) #[0, 2, 4] (by decide) (NDArray.ofArray [3] #[7, 8, 9] rfl)
    (by decide) = NDArray.ofArray [2, 3] #[7, 2, 8, 4, 9, 6] rfl := by decide +kernel

-- `a23[m2] = [7, 8, 9]`: the row is broadcast to the selection of shape `[1, 3]`.
example : a23.setMaskBy m2 (by decide) #[1] (by decide) (NDArray.ofArray [3] #[7, 8, 9] rfl)
    (by decide) = NDArray.ofArray [2, 3] #[1, 2, 3, 7, 8, 9] rfl := by decide +kernel

-- `a23[m23] = 0`.
example : a23.fillMask m23 (by decide) 0 = NDArray.ofArray [2, 3] #[0, 2, 0, 4, 0, 6] rfl := by
  decide +kernel

/-! ### Assignment with an index array along an axis -/

/-- `[2, 0, -1]`: the index `2` twice, the second time from the end; the last write wins. -/
def j3 : NDArray Int := NDArray.ofArray [3] #[2, 0, -1] rfl

-- `a23[:, j3] = [7, 8, 9]`: column `2` gets `7`, then `9`.
example : a23.setIndexArray j3 1 (by decide) (by decide +kernel) (NDArray.ofArray [3] #[7, 8, 9] rfl)
    (by decide) = NDArray.ofArray [2, 3] #[8, 2, 9, 8, 5, 9] rfl := by decide +kernel

-- `a23[[1], :] = 0` and `a23[:, j3] = 0`.
example : a23.fillIndexArray (NDArray.ofArray [1] #[1] rfl) 0 (by decide) (by decide +kernel) 0 =
    NDArray.ofArray [2, 3] #[1, 2, 3, 0, 0, 0] rfl := by decide +kernel
example : a23.fillIndexArray j3 1 (by decide) (by decide +kernel) 0 =
    NDArray.ofArray [2, 3] #[0, 2, 0, 0, 5, 0] rfl := by decide +kernel

/-! ### Indexing with several arrays: `takeAxes` -/

-- `a23[:, [2, -3]]`: one index array along axis `1`.
example : a23.takeAxes 1 [NDArray.ofArray [2] #[2, -3] rfl] [2] (by decide) (by decide)
    (by decide +kernel) = NDArray.ofArray [2, 2] #[3, 1, 6, 4] rfl := by decide +kernel

-- `a23[[1, 0], [[0], [2]]]`: two index arrays, broadcast together to the shape `[2, 2]`.
example : a23.takeAxes 0 [NDArray.ofArray [2] #[1, 0] rfl, NDArray.ofArray [2, 1] #[0, 2] rfl]
    [2, 2] (by decide) (by decide) (by decide +kernel) =
    NDArray.ofArray [2, 2] #[4, 1, 6, 3] rfl := by decide +kernel

end NumericTests.DecideIndexing
