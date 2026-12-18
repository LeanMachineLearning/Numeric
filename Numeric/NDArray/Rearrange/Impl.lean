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
`@[csimp]` theorem `lexsortOrder_eq_lexsortOrderImpl` substitutes it): the same stable sorts, on
arrays (`lexsortStep`), with the merge sort of `Storage.argsortLanes`.
-/

public section

universe u

namespace Numeric

namespace NDArray

variable {α : Type u}

/-- One stable sort of `lexsortOrderImpl`: the positions `order` sorted stably by the entries of `k`
at these positions, with `Storage.argsortLanes` on an `Array` (`argsortList`), which skips the merges
of runs already in order since NumPy's orders are total preorders. -/
@[specialize] def lexsortStep [SortOrder α] (order : Array Nat) (k : Array α) : Array Nat :=
  let vals : Array α := order.filterMap fun p => k[p]?
  let perm : Array Nat :=
    @Storage.argsortLanes α (Storage.array α) SortOrder.le true 1 vals.size 1 vals (by simp; rfl)
  perm.map fun r => order[r]?.getD 0

/-- The code of `lexsortOrder`: the same stable sorts, on arrays (`lexsortStep`). -/
@[specialize] def lexsortOrderImpl [SortOrder α] (n : Nat) (keys : List (Array α)) : List Nat :=
  (keys.foldl lexsortStep (Array.range n)).toList

end NDArray

end Numeric
