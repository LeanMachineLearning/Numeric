/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Pairwise
public import Numeric.NDArray.Reduce

/-!
# The code of the sums

`sumImpl` and `sumMapImpl` compute `NDArray.sum` and `NDArray.sumMap` (`Numeric.NDArray.Sum`, where
the `@[csimp]` theorems `sum_eq_sumImpl` and `sumMap_eq_sumMapImpl` substitute them): they reduce
with `reduceRuns`, which sums the contiguous fibers of a block of trailing axes in the buffer.
-/

public section

universe u v

namespace Numeric

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The code of `sum` (`sum_eq_sumImpl`). -/
@[specialize] def sumImpl [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceRuns id none m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The code of `sumMap` (`sumMap_eq_sumMapImpl`). -/
@[specialize] def sumMapImpl [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceRuns f (some bufferSize) m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

end NDArray

end Numeric
