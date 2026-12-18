/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic

/-!
# The results of `unique_all`

`UniqueAll α` holds the four results of `unique_all`: the type of the specification
`NDArray.uniqueAll` (`Numeric.NDArray.Set`) and of its code `NDArray.uniqueAllImpl`
(`Numeric.NDArray.Set.Impl`).
-/

public section

universe u

namespace Numeric

/-- The results of `unique_all`. -/
structure UniqueAll (α : Type u) [Storage α] where
  /-- The unique values, sorted. -/
  values : NDArray α
  /-- The position, in row-major order, of the first occurrence of each unique value. -/
  indices : NDArray Nat
  /-- The number of the unique value of each entry, with the shape of the array. -/
  inverseIndices : NDArray Nat
  /-- The number of occurrences of each unique value. -/
  counts : NDArray Nat

end Numeric
