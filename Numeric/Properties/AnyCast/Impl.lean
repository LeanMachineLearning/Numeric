/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyCast.Impl
import all Numeric.AnyCast.Impl
public import Numeric.Properties.Cast
public import Numeric.Properties.NDArray.Basic
import all Numeric.Cast

/-!
# Properties of `Numeric.AnyCast.Impl`

`castToD_eq`: the typed casts of `castToD` cast as `DType.cast?`, which the `@[csimp]` theorems of
the functions that cast arrays of any data type use.
-/

public section

namespace Numeric

namespace AnyNDArray

/-- `castTo` returns the array itself when it has the data type of `α`. -/
theorem castTo_of_ofAny? {α : Type} [Storage α] [HasDType α] [CastTarget α] [ComplexCastable α]
    {a : AnyNDArray} {x : NDArray α} (h : HasDType.ofAny? a = some x) : castTo α a = some x := by
  simp [castTo, h]

/-- `castTo` is `castMap` when the array does not have the data type of `α`. -/
theorem castTo_of_ofAny?_eq_none {α : Type} [Storage α] [HasDType α] [CastTarget α]
    [ComplexCastable α] {a : AnyNDArray} (h : HasDType.ofAny? (α := α) a = none) :
    castTo α a = castMap α a := by
  simp [castTo, h]

/-- `castMap` casts every array of a real data type, and an array of a complex data type exactly
when complex numbers cast to `α`. -/
theorem isSome_castMap {α : Type} [Storage α] [CastTarget α] [ComplexCastable α]
    (a : AnyNDArray) :
    (castMap α a).isSome =
      (a.dtype.kind != .complex || (ComplexCastable.complexCastTarget? (β := α)).isSome) := by
  obtain ⟨d, x⟩ := a
  cases d <;> simp only [castMap, Option.isSome_some, DType.kind] <;> try rfl
  all_goals cases ComplexCastable.complexCastTarget? (β := α) <;> rfl

/-- The typed casts of `castToD` are the casts of `astype` (`DType.cast?`); when `a` has the data
type `d`, `castToD` returns `a.arr` itself, which `a.arr.map` of the cast is. -/
theorem castToD_eq (d : DType) (a : AnyNDArray) :
    castToD d a = (DType.cast? a.dtype d).map (fun c => a.arr.map c) := by
  obtain ⟨s, x⟩ := a
  cases d <;> cases s <;>
    first
    | rfl
    | exact congrArg some (NDArray.map_eq_self (fun v => by
        simp [AsType.cast, CastTarget.ofBool, CastTarget.ofInt64, CastTarget.ofUInt64,
          CastTarget.ofFloat32, CastTarget.ofFloat, ComplexCastTarget.ofComplex64,
          ComplexCastTarget.ofComplex128]) x).symm

end AnyNDArray

end Numeric
