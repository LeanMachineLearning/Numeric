/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.DType
public import Numeric.Properties.DType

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
  standard leaves the promotion unspecified: between booleans, integers and floating-point numbers
  (real or complex), and between `uint64` and a signed integer type. NumPy agrees with the standard where the
  standard specifies the result (`resultType_eq_of_promote?_eq_some`).

NumPy's safe casting allows the casts of `int64` and `uint64` to `float64` and `complex128`, which can
round; so does the promotion of `int64` and `uint64`, to `float64`.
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

end DType

end Numeric
