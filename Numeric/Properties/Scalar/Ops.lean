/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Scalar.Ops

/-!
# Properties of `Numeric.Scalar.Ops`

On booleans, the bitwise functions of `BitOps`, computed on bytes, are the logical ones.
-/

public section

namespace Numeric

@[simp] theorem BitOps.bitwiseAnd_bool (a b : Bool) : BitOps.bitwiseAnd a b = (a && b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem BitOps.bitwiseOr_bool (a b : Bool) : BitOps.bitwiseOr a b = (a || b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem BitOps.bitwiseXor_bool (a b : Bool) : BitOps.bitwiseXor a b = xor a b := by
  cases a <;> cases b <;> rfl

@[simp] theorem BitOps.bitwiseInvert_bool (a : Bool) : BitOps.bitwiseInvert a = !a := rfl

end Numeric
