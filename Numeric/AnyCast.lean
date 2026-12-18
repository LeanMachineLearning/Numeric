/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyCast.Impl
public import Numeric.Properties.AnyCast.Impl
import all Numeric.AnyCast.Impl

/-!
# Casting arrays of any data type

`AnyNDArray.astype? a dt` casts the entries of `a` to the data type `dt`, as NumPy's `a.astype(dt)`,
with the casts of `DType.cast?` (`Numeric.Cast`). It is a specification: its code is `astype?Impl`
(`astype?_eq_astype?Impl`), which casts in a loop compiled for the two data types
(`Numeric.AnyCast.Impl`).
-/

public section

namespace Numeric

namespace AnyNDArray

/-- The array with the entries of `a` cast to the data type `dt`, as NumPy's `a.astype(dt)`. Fails
from a complex type to a real type other than `bool`. This is the specification; the code is
`astype?Impl` (`astype?_eq_astype?Impl`). -/
noncomputable def astype? (a : AnyNDArray) (dt : DType) : Except String AnyNDArray :=
  match DType.cast? a.dtype dt with
  | some f => .ok ⟨dt, a.arr.map f⟩
  | none => .error s!"cannot cast {a.dtype} to {dt}: complex numbers cast only to complex types and bool"

/-- The code of `astype?` computes `astype?`. -/
@[csimp] theorem astype?_eq_astype?Impl : @astype? = @astype?Impl := by
  funext a dt
  unfold astype? astype?Impl
  rw [castToD_eq]
  cases DType.cast? a.dtype dt <;> rfl

/-- The array with the entries of `a` cast to the data type `dt`, as NumPy's `a.astype(dt)`. Panics
from a complex type to a real type other than `bool`. -/
def astype! (a : AnyNDArray) (dt : DType) : AnyNDArray :=
  match a.astype? dt with
  | .ok b => b
  | .error e => panic! e

end AnyNDArray

end Numeric
