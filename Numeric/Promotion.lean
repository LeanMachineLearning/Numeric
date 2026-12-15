/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.DType

/-!
# Type promotion

The data type of the result of an operation on arrays of two data types.

* `DType.canCast a b`: NumPy's safe casting, `np.can_cast(a, b, 'safe')`. It is a partial order
  (`canCast_refl`, `canCast_trans`, `canCast_antisymm`).
* `DType.resultType a b`: NumPy's `np.result_type(a, b)` (NEP 50, NumPy 2), defined for every pair of
  data types. It is commutative. It is a minimal upper bound of `a` and `b` for `canCast`
  (`canCast_resultType_left`, `canCast_resultType_right`, `eq_resultType_of_canCast`): promotion
  never loses values, in the sense of safe casting, and goes no higher than needed. It is the least
  upper bound when `a` and `b` have the same kind (`canCast_resultType_of_canCast`), but not always:
  `int8` and `uint16` promote to `int32`, although both cast safely to `float32`, and promotion is
  not associative (`resultType_not_assoc`).
* `DType.promote? a b`: the promotion table of the array API standard, which is `none` where the
  standard leaves the promotion unspecified: between data types of different kinds (booleans,
  integers, floating-point numbers, real or complex), except between real and complex floating-point
  numbers, and between `uint64` and a signed integer type. NumPy agrees with the standard where the
  standard specifies the result (`resultType_eq_of_promote?_eq_some`).

NumPy's safe casting allows the casts of `int64` and `uint64` to `float64`, and of `int32` and `uint32`
to `complex128`, which can round; so does the promotion of `int64` and `uint64`, to `float64`.
-/

@[expose] public section

namespace Numeric

namespace DType

/-- The kinds of data types. -/
inductive Kind where
  | bool | int | uint | float | complex
deriving Repr, DecidableEq, Inhabited

/-- The kind of a data type. -/
def kind : DType → Kind
  | .bool => .bool
  | .int8 | .int16 | .int32 | .int64 => .int
  | .uint8 | .uint16 | .uint32 | .uint64 => .uint
  | .float32 | .float64 => .float
  | .complex64 | .complex128 => .complex

/-- The number of bits of an entry. -/
def bits (dt : DType) : Nat := 8 * dt.itemsize

/-- Whether the entries of `src` can be cast to `dst` safely, as NumPy's
`np.can_cast(src, dst, 'safe')`: `bool` casts to everything; an integer type casts to the integer
types that contain its range, to `float32` and `complex64` if it has at most 16 bits, and to `float64`
and `complex128`; a floating-point type casts to the wider ones, and to the complex types whose parts
are at least as wide. -/
def canCast (src dst : DType) : Bool :=
  match src.kind, dst.kind with
  | .bool, _ => true
  | .int, .int | .uint, .uint | .float, .float | .complex, .complex => src.bits ≤ dst.bits
  | .uint, .int => src.bits < dst.bits
  | .int, .float | .uint, .float => src.bits ≤ 16 || dst == .float64
  | .int, .complex | .uint, .complex => src.bits ≤ 16 || dst == .complex128
  | .float, .complex => 2 * src.bits ≤ dst.bits
  | _, _ => false

/-- The integer type of a given number of bits, `int64` for more than 32 bits. -/
def intOfBits (n : Nat) : DType :=
  if n ≤ 8 then .int8 else if n ≤ 16 then .int16 else if n ≤ 32 then .int32 else .int64

/-- NumPy's promotion of data types of different kinds, or of the same kind, `a` being the one of
the lesser kind (`bool < int, uint < float < complex`). -/
def resultTypeAux (a b : DType) : DType :=
  match a.kind, b.kind with
  | .bool, _ => b
  | .int, .int | .uint, .uint | .float, .float | .complex, .complex => if a.bits ≤ b.bits then b else a
  | .int, .uint => if b.bits < a.bits then a else if b.bits < 64 then intOfBits (2 * b.bits) else .float64
  | .uint, .int => if a.bits < b.bits then b else if a.bits < 64 then intOfBits (2 * a.bits) else .float64
  | .int, .float | .uint, .float => if a.bits ≤ 16 then b else .float64
  | .int, .complex | .uint, .complex => if a.bits ≤ 16 then b else .complex128
  | .float, .complex => if 2 * a.bits ≤ b.bits then b else .complex128
  | _, _ => a

/-- The order of the kinds for promotion. -/
def Kind.rank : Kind → Nat
  | .bool => 0
  | .int | .uint => 1
  | .float => 2
  | .complex => 3

/-- NumPy's `np.result_type(a, b)`: the data type of the result of an arithmetic operation on arrays
of data types `a` and `b`. Where the array API standard leaves the result unspecified (see
`promote?`), this is NumPy's choice: `bool` gives way to any type; an integer type with at most 16
bits gives way to `float32` and `complex64`, and a wider one gives `float64` or `complex128`;
`uint64` with a signed integer type gives `float64`. -/
def resultType (a b : DType) : DType :=
  if a.kind.rank ≤ b.kind.rank then resultTypeAux a b else resultTypeAux b a

/-- The promotion table of the array API standard: the type of the result of an operation on arrays
of data types `a` and `b`, or `none` where the standard does not specify it (mixed kinds, other than
real and complex floating-point numbers; `uint64` with a signed integer type). -/
def promote? (a b : DType) : Option DType :=
  match a.kind, b.kind with
  | .bool, .bool | .int, .int | .uint, .uint | .float, .float | .complex, .complex
  | .float, .complex | .complex, .float => some (resultType a b)
  | .int, .uint | .uint, .int =>
    if a == .uint64 || b == .uint64 then none else some (resultType a b)
  | _, _ => none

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
