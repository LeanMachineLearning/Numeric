/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Promotion
import all Numeric.Promotion
public import Numeric.Properties.DType

/-!
# Properties of `Numeric.Promotion`

The theorems about the definitions of `Numeric.Promotion`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.Promotion`.
-/

public section


namespace Numeric

namespace DType

/-! ### Safe casting is a partial order -/

theorem canCast_refl (a : DType) : canCast a a := by
  cases a <;> decide

theorem canCast_trans {a b c : DType} (hab : canCast a b) (hbc : canCast b c) : canCast a c := by
  revert hab hbc
  cases a <;> cases b <;> cases c <;> decide

theorem canCast_antisymm {a b : DType} (hab : canCast a b) (hba : canCast b a) : a = b := by
  revert hab hba
  cases a <;> cases b <;> decide

theorem canCast_bool (a : DType) : canCast .bool a := by
  cases a <;> decide

/-! ### Promotion -/

theorem resultType_comm (a b : DType) : resultType a b = resultType b a := by
  cases a <;> cases b <;> decide

@[simp] theorem resultType_self (a : DType) : resultType a a = a := by
  cases a <;> decide

@[simp] theorem resultType_bool_left (a : DType) : resultType .bool a = a := by
  cases a <;> decide

@[simp] theorem resultType_bool_right (a : DType) : resultType a .bool = a := by
  cases a <;> decide

/-- Promotion never loses values: the entries of `a` cast safely to the promoted type. -/
theorem canCast_resultType_left (a b : DType) : canCast a (resultType a b) := by
  cases a <;> cases b <;> decide

/-- Promotion never loses values: the entries of `b` cast safely to the promoted type. -/
theorem canCast_resultType_right (a b : DType) : canCast b (resultType a b) := by
  rw [resultType_comm]; exact canCast_resultType_left b a

/-- The promoted type is a minimal type to which both types cast safely: no other such type casts
safely to it. It need not be the least one: `int8` and `uint16` both cast safely to `int32` and to
`float32`, and promote to `int32` (`resultType_not_assoc`). -/
theorem eq_resultType_of_canCast {a b c : DType} (ha : canCast a c) (hb : canCast b c)
    (hc : canCast c (resultType a b)) : c = resultType a b := by
  revert ha hb hc
  cases a <;> cases b <;> cases c <;> decide

/-- When both types have the same kind, or one of them casts safely to the other, the promoted type
is the least type to which both cast safely. -/
theorem canCast_resultType_of_canCast {a b c : DType}
    (hab : a.kind = b.kind ∨ canCast a b ∨ canCast b a) (ha : canCast a c) (hb : canCast b c) :
    canCast (resultType a b) c := by
  revert hab ha hb
  cases a <;> cases b <;> cases c <;> decide

theorem resultType_eq_right_iff {a b : DType} : resultType a b = b ↔ canCast a b := by
  constructor
  · intro h; rw [← h]; exact canCast_resultType_left a b
  · revert a b; intro a b; cases a <;> cases b <;> decide

theorem resultType_eq_left_iff {a b : DType} : resultType a b = a ↔ canCast b a := by
  rw [resultType_comm]; exact resultType_eq_right_iff

/-- NumPy's promotion is not associative. -/
theorem resultType_not_assoc :
    resultType (resultType .int8 .uint16) .float32 ≠ resultType .int8 (resultType .uint16 .float32) := by
  decide

/-! ### The standard's table -/

theorem promote?_comm (a b : DType) : promote? a b = promote? b a := by
  cases a <;> cases b <;> decide

/-- NumPy follows the standard where the standard specifies the promoted type. -/
theorem resultType_eq_of_promote?_eq_some {a b c : DType} (h : promote? a b = some c) :
    resultType a b = c := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-- The standard specifies the promotion of two types of the same kind, except `uint64` with a
signed integer type, and the promotion of real and complex floating-point types. -/
theorem promote?_isSome_iff {a b : DType} : (promote? a b).isSome ↔
    (a.kind = b.kind ∨ (a.kind = .int ∧ b.kind = .uint ∨ a.kind = .uint ∧ b.kind = .int) ∧
        a ≠ .uint64 ∧ b ≠ .uint64 ∨
      a.kind = .float ∧ b.kind = .complex ∨ a.kind = .complex ∧ b.kind = .float) := by
  cases a <;> cases b <;> decide

end DType

end Numeric
