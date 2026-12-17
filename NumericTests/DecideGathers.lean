/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of the gathers

The operations that move entries around (concatenations, stacks, tiles, repeats, rolls, diagonals,
…) are specifications, with `@[csimp]` twins (`AGENTS.md`, "Specifications as definitions"). These
checks evaluate the specifications by `decide +kernel` on small integer arrays, as
`NumericTests/Decide.lean` does for `transpose`.
-/

open Numeric

namespace NumericTests.DecideGathers

/-- `[[1, 2, 3], [4, 5, 6]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl

/-- `[[7, 8, 9]]`. -/
def b13 : NDArray Int := NDArray.ofArray [1, 3] #[7, 8, 9] rfl

/-! ### Concatenating and stacking -/

example : NDArray.concat [a23, b13] 0 (by decide) =
    NDArray.ofArray [3, 3] #[1, 2, 3, 4, 5, 6, 7, 8, 9] rfl := by decide +kernel

example : NDArray.concat [a23, a23] 1 (by decide) =
    NDArray.ofArray [2, 6] #[1, 2, 3, 1, 2, 3, 4, 5, 6, 4, 5, 6] rfl := by decide +kernel

example : NDArray.stack [a23, a23.map (· * 10)] [2, 3] (by decide) 1 (by decide) =
    NDArray.ofArray [2, 2, 3] #[1, 2, 3, 10, 20, 30, 4, 5, 6, 40, 50, 60] rfl := by decide +kernel

/-! ### Selecting, tiling and repeating -/

-- `a23[:, 1]`.
example : a23.select 1 1 (by decide) = NDArray.ofArray [2] #[2, 5] rfl := by decide +kernel

example : b13.tile [2, 2] = NDArray.ofArray [2, 6] #[7, 8, 9, 7, 8, 9, 7, 8, 9, 7, 8, 9] rfl := by
  decide +kernel

-- The rows of `a23` repeated `0` and `2` times.
example : a23.repeat 0 [0, 2] (by decide) = NDArray.ofArray [2, 3] #[4, 5, 6, 4, 5, 6] rfl := by
  decide +kernel

example : a23.repeatBy 1 (by decide) #[2, 2, 0] (by decide) =
    NDArray.ofArray [2, 3] #[3, 3, 1, 6, 6, 4] rfl := by decide +kernel

/-! ### Flipping and rolling -/

example : a23.flip [true, true] = NDArray.ofArray [2, 3] #[6, 5, 4, 3, 2, 1] rfl := by
  decide +kernel


example : a23.roll [1, -1] = NDArray.ofArray [2, 3] #[5, 6, 4, 2, 3, 1] rfl := by decide +kernel

example : a23.rollFlat 2 = NDArray.ofArray [2, 3] #[5, 6, 1, 2, 3, 4] rfl := by decide +kernel

example : a23.rollSlabs 2 3 1 rfl (by decide) = NDArray.ofArray [2, 3] #[3, 1, 2, 6, 4, 5] rfl := by
  decide +kernel

example : a23.rollAxisBy 1 (by decide) 3 1 rfl (by decide) =
    NDArray.ofArray [2, 3] #[3, 1, 2, 6, 4, 5] rfl := by decide +kernel

/-! ### Affine gathers -/

/-- The transpose of `a23` reads it at the positions `j₀ + 3 * j₁`. -/
theorem affineValid_transpose : a23.AffineValid [3, 2] 0 [1, 3] := by
  intro j hj
  match j, hj with
  | [x, y], ⟨hx, hy, _⟩ =>
    simp only [dot_cons_cons, dot_nil_left]
    have : a23.shape.size = 6 := rfl
    rw [this]
    lia

example : a23.gatherAffine [3, 2] 0 [1, 3] rfl affineValid_transpose =
    NDArray.ofArray [3, 2] #[1, 4, 2, 5, 3, 6] rfl := by decide +kernel

example : a23.gatherAffineRows [3, 2] 0 [1, 3] affineValid_transpose [3] 2 [1] 3 rfl rfl rfl =
    NDArray.ofArray [3, 2] #[1, 4, 2, 5, 3, 6] rfl := by decide +kernel

/-! ### Gathers along an axis -/

-- Rows of two entries, each from position `1` of a slab of three.
example : a23.gatherMid [2, 2] 2 1 2 3 rfl (by decide) (fun _ _ => ⟨1, by decide⟩) =
    NDArray.ofArray [2, 2] #[2, 3, 5, 6] rfl := by decide +kernel


-- The columns `2, 0` of `a23`.
example : a23.gatherAxis 1 (by decide) [2] [2, 2] (by decide)
    (fun i _ => if i = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩) =
    NDArray.ofArray [2, 2] #[3, 1, 6, 4] rfl := by decide +kernel

/-! ### Diagonals, outer products and `argwhere` -/

/-- `[1, 2]`. -/
def v2 : NDArray Int := NDArray.ofArray [2] #[1, 2] rfl

-- The diagonal of `a23` at offset `1`.
example : a23.diagLast [] 2 3 rfl 1 = NDArray.ofArray [2] #[2, 6] rfl := by decide +kernel

example : a23.diagonal? (-1) = some (NDArray.ofArray [1] #[4] rfl) := by decide +kernel

-- The diagonal of the axes `2` and `0` of an array of shape `[2, 1, 3]`.
example : (NDArray.ofArray [2, 1, 3] #[0, 1, 2, 3, 4, 5] rfl : NDArray Int).diagonal? 0 2 0 =
    some (NDArray.ofArray [1, 2] #[0, 4] rfl) := by decide +kernel

example : a23.diagonal? 0 1 1 = none := by decide +kernel

-- `v2` on the diagonal at offset `1` of a `3 × 3` matrix.
example : v2.diagMatrixAux 2 rfl 0 1 (by decide) =
    NDArray.ofArray [3, 3] #[0, 1, 0, 0, 0, 2, 0, 0, 0] rfl := by decide +kernel

example : NDArray.outerWith (· * ·) v2 a23 =
    NDArray.ofArray [2, 6] #[1, 2, 3, 4, 5, 6, 2, 4, 6, 8, 10, 12] rfl := by decide +kernel

example : a23.argwhereBy (· > 2) = NDArray.ofArray [4, 2] #[0, 2, 1, 0, 1, 1, 1, 2] rfl := by
  decide +kernel

/-! ### Padding -/

example : v2.pad? [(1, 2)] .constant 0 = some (NDArray.ofArray [5] #[0, 1, 2, 0, 0] rfl) := by
  decide +kernel

example : a23.pad? [(0, 1), (1, 1)] .edge 0 =
    some (NDArray.ofArray [3, 5] #[1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 4, 4, 5, 6, 6] rfl) := by
  decide +kernel

example : a23.pad? [(0, 0), (2, 2)] .reflect 0 =
    some (NDArray.ofArray [2, 7] #[3, 2, 1, 2, 3, 2, 1, 6, 5, 4, 5, 6, 5, 4] rfl) := by
  decide +kernel

example : a23.pad? [(1, 1)] .wrap 0 = none := by decide +kernel

end NumericTests.DecideGathers
