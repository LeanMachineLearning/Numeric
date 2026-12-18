/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sort

/-!
# The code of `lexsort`

`lexsortOrderImpl` computes `NDArray.lexsortOrder` (`Numeric.NDArray.Rearrange`, where the
`@[csimp]` theorem `lexsortOrder_eq_lexsortOrderImpl` substitutes it): the same stable sorts, with
`argsortList`.
-/

public section

universe u

namespace Numeric

namespace NDArray

variable {α : Type u}

/-- The code of `lexsortOrder`: the same, sorted with `argsortList`. -/
def lexsortOrderImpl [SortOrder α] (n : Nat) (keys : List (Array α)) : List Nat :=
  keys.foldl (fun order k => (argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map
    fun r => order.getD r 0) (List.range n)

end NDArray

end Numeric
