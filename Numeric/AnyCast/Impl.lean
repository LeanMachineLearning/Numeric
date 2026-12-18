/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast

/-!
# Typed casts of arrays of any data type

The code of `AnyNDArray.astype?` (`Numeric.AnyCast`), and the casts of the other functions on arrays
of any data type (`Numeric.AnyArith`, `Numeric.AnyReduce`).

The array `a.arr` of an `AnyNDArray` has the type `NDArray a.dtype.type`, whose storage is the
instance `DType.instStorage a.dtype`, chosen when the program runs. Code written for it compiles
once, for every data type: each entry is boxed and each operation is an indirect call. The functions
of this file branch on the data types instead, and view the arrays as `NDArray Float`,
`NDArray Int8`, …, with the storage of these types, so that the code of each branch compiles for its
types:

* `dtype_match% d [x, y] with | float64 => t | int8 int16 => u | others => v` matches the data type
  `d` and the arrays `x y : NDArray d.type`, and views the arrays, in the branch of each data type
  named, as arrays of its Lean type.
* `castMap α a` casts the entries of `a` to `α`, as `DType.cast?`, with a loop compiled for each data
  type of `a`; `castTo α a` is `castMap α a` without a copy when `a` has the data type of `α`;
  `castToD d a` is `castTo` for the Lean type of the data type `d`.
* `astype?Impl` is the code of `astype?`.
-/

public section

namespace Numeric

/-! ### Branching on data types -/

/-- An alternative of `dtype_match%`: names of data types, and the term of their branch. -/
syntax dtypeMatchAlt := " | " ident+ " => " term

/-- `dtype_match% d [x, y] with | float64 => t | int8 int16 => u | others => v` matches the data
type `d`, and the arrays `x y : NDArray d.type` of the list (which may be omitted). In the branch of
each data type named, it views `x` and `y` as arrays of the Lean type of the data type (`Float` for
`float64`), with the storage of that type, so that the branch compiles for it: through `d.type`,
the storage would be the instance `DType.instStorage d` chosen when the program runs. `others`
matches the data types that no alternative names. -/
syntax "dtype_match% " term:max (" [" ident,* "]")? " with" (ppLine dtypeMatchAlt)+ : term

open Lean in
/-- The Lean type of the entries of the data type of name `n`. -/
meta def dtypeEntryType (n : Ident) : MacroM Term :=
  match n.getId with
  | `bool => `(Bool)
  | `int8 => `(Int8)
  | `int16 => `(Int16)
  | `int32 => `(Int32)
  | `int64 => `(Int64)
  | `uint8 => `(UInt8)
  | `uint16 => `(UInt16)
  | `uint32 => `(UInt32)
  | `uint64 => `(UInt64)
  | `float32 => `(Float32)
  | `float64 => `(Float)
  | `complex64 => `(Numeric.Complex64)
  | `complex128 => `(Numeric.Complex128)
  | _ => Macro.throwErrorAt n s!"unknown data type {n.getId}"

open Lean in
/-- The branch of the data type of name `n` in `dtype_match%`: the term of the alternative that names
it (or `others`), with the arrays `xs` viewed as arrays of its Lean type. -/
meta def dtypeMatchBranch (alts : Array (TSyntax `Numeric.dtypeMatchAlt)) (xs : Array Ident)
    (n : Name) : MacroM Term := do
  let mut others : Option Term := none
  for alt in alts do
    let `(dtypeMatchAlt| | $ns* => $body) := alt | Macro.throwUnsupported
    for m in ns do
      if m.getId == n then
        let ty ← dtypeEntryType m
        let mut b := body
        for x in xs.reverse do
          b ← `(let $x : Numeric.NDArray $ty := $x; $b)
        return b
      if m.getId == `others then others := some body
  match others with
  | some body => return body
  | none => Macro.throwError s!"dtype_match%: no alternative for the data type {n}"

open Lean in
macro_rules
  | `(dtype_match% $d $[[$xs?,*]]? with $alts*) => do
    let xs : Array Ident := match xs? with
      | some xs => xs.getElems
      | none => #[]
    let br := dtypeMatchBranch alts xs
    match xs with
    | #[] => `(match $d:term with
        | .bool => $(← br `bool) | .int8 => $(← br `int8) | .int16 => $(← br `int16)
        | .int32 => $(← br `int32) | .int64 => $(← br `int64) | .uint8 => $(← br `uint8)
        | .uint16 => $(← br `uint16) | .uint32 => $(← br `uint32) | .uint64 => $(← br `uint64)
        | .float32 => $(← br `float32) | .float64 => $(← br `float64)
        | .complex64 => $(← br `complex64) | .complex128 => $(← br `complex128))
    | #[x] => `(match $d:term, $x:ident with
        | .bool, $x => $(← br `bool) | .int8, $x => $(← br `int8) | .int16, $x => $(← br `int16)
        | .int32, $x => $(← br `int32) | .int64, $x => $(← br `int64)
        | .uint8, $x => $(← br `uint8) | .uint16, $x => $(← br `uint16)
        | .uint32, $x => $(← br `uint32) | .uint64, $x => $(← br `uint64)
        | .float32, $x => $(← br `float32) | .float64, $x => $(← br `float64)
        | .complex64, $x => $(← br `complex64) | .complex128, $x => $(← br `complex128))
    | #[x, y] => `(match $d:term, $x:ident, $y:ident with
        | .bool, $x, $y => $(← br `bool) | .int8, $x, $y => $(← br `int8)
        | .int16, $x, $y => $(← br `int16) | .int32, $x, $y => $(← br `int32)
        | .int64, $x, $y => $(← br `int64) | .uint8, $x, $y => $(← br `uint8)
        | .uint16, $x, $y => $(← br `uint16) | .uint32, $x, $y => $(← br `uint32)
        | .uint64, $x, $y => $(← br `uint64) | .float32, $x, $y => $(← br `float32)
        | .float64, $x, $y => $(← br `float64) | .complex64, $x, $y => $(← br `complex64)
        | .complex128, $x, $y => $(← br `complex128))
    | _ => Macro.throwError "dtype_match%: at most two arrays"

/-! ### Casts -/

/-- Whether complex numbers cast to `β` (as `astype`, `DType.cast?`), and how: the casts of
`ComplexCastTarget β` for `Bool` and the complex types, and `none` for the other types, to which
`astype` does not cast complex numbers. -/
class ComplexCastable (β : Type) where
  /-- The casts from the complex types, if complex numbers cast to `β`. -/
  complexCastTarget? : Option (ComplexCastTarget β)

instance : ComplexCastable Bool := ⟨some inferInstance⟩
instance : ComplexCastable Int8 := ⟨none⟩
instance : ComplexCastable Int16 := ⟨none⟩
instance : ComplexCastable Int32 := ⟨none⟩
instance : ComplexCastable Int64 := ⟨none⟩
instance : ComplexCastable UInt8 := ⟨none⟩
instance : ComplexCastable UInt16 := ⟨none⟩
instance : ComplexCastable UInt32 := ⟨none⟩
instance : ComplexCastable UInt64 := ⟨none⟩
instance : ComplexCastable Float32 := ⟨none⟩
instance : ComplexCastable Float := ⟨none⟩
instance : ComplexCastable Complex64 := ⟨some inferInstance⟩
instance : ComplexCastable Complex128 := ⟨some inferInstance⟩

namespace AnyNDArray

/-- The entries of `a` cast to `α`, as `astype` (`DType.cast?`), with a loop compiled for each data
type of `a`; `none` from a complex type to a type to which complex numbers do not cast. -/
@[specialize] def castMap (α : Type) [Storage α] [CastTarget α] [ComplexCastable α]
    (a : AnyNDArray) : Option (NDArray α) :=
  match a with
  | ⟨.bool, x⟩ => let x : NDArray Bool := x; some (x.map AsType.cast)
  | ⟨.int8, x⟩ => let x : NDArray Int8 := x; some (x.map AsType.cast)
  | ⟨.int16, x⟩ => let x : NDArray Int16 := x; some (x.map AsType.cast)
  | ⟨.int32, x⟩ => let x : NDArray Int32 := x; some (x.map AsType.cast)
  | ⟨.int64, x⟩ => let x : NDArray Int64 := x; some (x.map AsType.cast)
  | ⟨.uint8, x⟩ => let x : NDArray UInt8 := x; some (x.map AsType.cast)
  | ⟨.uint16, x⟩ => let x : NDArray UInt16 := x; some (x.map AsType.cast)
  | ⟨.uint32, x⟩ => let x : NDArray UInt32 := x; some (x.map AsType.cast)
  | ⟨.uint64, x⟩ => let x : NDArray UInt64 := x; some (x.map AsType.cast)
  | ⟨.float32, x⟩ => let x : NDArray Float32 := x; some (x.map AsType.cast)
  | ⟨.float64, x⟩ => let x : NDArray Float := x; some (x.map AsType.cast)
  | ⟨.complex64, x⟩ =>
    let x : NDArray Complex64 := x
    match ComplexCastable.complexCastTarget? (β := α) with
    | some inst => letI := inst; some (x.map AsType.cast)
    | none => none
  | ⟨.complex128, x⟩ =>
    let x : NDArray Complex128 := x
    match ComplexCastable.complexCastTarget? (β := α) with
    | some inst => letI := inst; some (x.map AsType.cast)
    | none => none

/-- `castMap α a`, without a copy when `a` has the data type of `α`: the cast is then the identity. -/
@[specialize] def castTo (α : Type) [Storage α] [HasDType α] [CastTarget α] [ComplexCastable α]
    (a : AnyNDArray) : Option (NDArray α) :=
  match HasDType.ofAny? (α := α) a with
  | some x => some x
  | none => castMap α a

/-- `castTo` for the Lean type of the data type `d`: the entries of `a` cast to `d`, or `none` if
`astype` does not cast `a` to `d` (`castToD_eq`). -/
def castToD (d : DType) (a : AnyNDArray) : Option (NDArray d.type) :=
  match d with
  | .bool => (castTo Bool a : Option (NDArray Bool))
  | .int8 => (castTo Int8 a : Option (NDArray Int8))
  | .int16 => (castTo Int16 a : Option (NDArray Int16))
  | .int32 => (castTo Int32 a : Option (NDArray Int32))
  | .int64 => (castTo Int64 a : Option (NDArray Int64))
  | .uint8 => (castTo UInt8 a : Option (NDArray UInt8))
  | .uint16 => (castTo UInt16 a : Option (NDArray UInt16))
  | .uint32 => (castTo UInt32 a : Option (NDArray UInt32))
  | .uint64 => (castTo UInt64 a : Option (NDArray UInt64))
  | .float32 => (castTo Float32 a : Option (NDArray Float32))
  | .float64 => (castTo Float a : Option (NDArray Float))
  | .complex64 => (castTo Complex64 a : Option (NDArray Complex64))
  | .complex128 => (castTo Complex128 a : Option (NDArray Complex128))

/-- The code of `astype?`: the cast of `castToD`, in a loop compiled for the two data types. -/
def astype?Impl (a : AnyNDArray) (dt : DType) : Except String AnyNDArray :=
  match castToD dt a with
  | some x => .ok ⟨dt, x⟩
  | none => .error s!"cannot cast {a.dtype} to {dt}: complex numbers cast only to complex types and bool"

end AnyNDArray

end Numeric
