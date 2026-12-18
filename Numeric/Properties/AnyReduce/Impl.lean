/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyReduce.Impl
import all Numeric.AnyReduce.Impl

/-!
# Properties of `Numeric.AnyReduce.Impl`

The results of `okOrTyped`. The `@[csimp]` theorems of the twins are in `Numeric.AnyReduce`.
-/

public section

namespace Numeric

namespace AnyNDArray

@[simp] theorem okOrTyped_some {α : Type} [Storage α] [HasDType α] (r : NDArray α) (msg : String) :
    okOrTyped (some r) msg = .ok (HasDType.toAny r) := by
  rfl

@[simp] theorem okOrTyped_none {α : Type} [Storage α] [HasDType α] (msg : String) :
    okOrTyped (none : Option (NDArray α)) msg = .error msg := by
  rfl

end AnyNDArray

end Numeric
