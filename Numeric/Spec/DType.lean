/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.DType
import all Numeric.DType
public import Numeric.Spec.NDArray.Basic
public import Numeric.Spec.Complex

/-!
# Properties of `Numeric.DType`

The theorems about the definitions of `Numeric.DType`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.DType`.
-/

public section


namespace Numeric

namespace DType

theorem mem_all (dt : DType) : dt ∈ all := by
  cases dt <;> simp [all]

end DType

namespace AnyNDArray

end AnyNDArray

end Numeric
