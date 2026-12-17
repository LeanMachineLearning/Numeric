/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of order, sets, search and histograms

The specifications of `Numeric.NDArray.Sort`, `Search` and `Set` that have `@[csimp]` twins,
evaluated by `decide +kernel` on small integer arrays, as in `NumericTests/Decide.lean`.
-/

open Numeric

namespace NumericTests.DecideOrder

/-- `[[3, 1, 2], [1, 3, 1]]`. -/
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[3, 1, 2, 1, 3, 1] rfl

/-! ### Lanes: `mapLanes` and `argsortBy` -/

-- Every row reversed.
example : a23.mapLanes List.reverse (fun _ => List.length_reverse) 1 (by decide) =
    NDArray.ofArray [2, 3] #[2, 1, 3, 1, 3, 1] rfl := by decide +kernel

-- The positions of every row in ascending order: stable, so equal entries keep their order.
example : a23.argsortBy (fun x y => decide (x ≤ y)) 1 (by decide) =
    NDArray.ofArray [2, 3] #[1, 2, 0, 0, 2, 1] rfl := by decide +kernel

-- Every column, in descending order.
example : a23.argsortBy (fun x y => decide (y ≤ x)) 0 (by decide) =
    NDArray.ofArray [2, 3] #[0, 1, 0, 1, 0, 1] rfl := by decide +kernel

end NumericTests.DecideOrder
