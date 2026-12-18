/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
import all Numeric.Cast
public import Numeric.Properties.Promotion

/-!
# Properties of `Numeric.Cast`

The theorems about the definitions of `Numeric.Cast`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.Cast`.
-/

public section


namespace Numeric

namespace CastTarget

end CastTarget

namespace ComplexCastTarget

end ComplexCastTarget

namespace AsType

open CastTarget ComplexCastTarget

variable {β : Type}

end AsType

/-! ### Arrays -/

namespace NDArray

variable {α : Type} [Storage α]

@[simp] theorem shape_astype (β : Type) [Storage β] [AsType α β] (a : NDArray α) :
    (a.astype β).shape = a.shape := by rfl

@[simp] theorem getElem_astype (β : Type) [Storage β] [AsType α β] (a : NDArray α) (i : List Nat)
    (h : InBounds i (a.astype β).shape) : (a.astype β)[i] = AsType.cast (a[i]'(by simpa using h)) :=
  getElem_map _ a i h

end NDArray

namespace DType

theorem isSome_cast? (src dst : DType) : (cast? src dst).isSome = castable src dst := by
  cases src <;> cases dst <;> rfl

/-- Safe casts are always allowed. -/
theorem castable_of_canCast {src dst : DType} (h : canCast src dst) : castable src dst := by
  revert h
  cases src <;> cases dst <;> decide

theorem isSome_finfo? (dt : DType) :
    (finfo? dt).isSome ↔ dt.kind = .float ∨ dt.kind = .complex := by
  cases dt <;> decide

theorem isSome_iinfo? (dt : DType) : (iinfo? dt).isSome ↔ dt.kind = .int ∨ dt.kind = .uint := by
  cases dt <;> decide

end DType

/-! ### Arrays of any data type -/

namespace AnyNDArray

theorem astype?_eq_ok {a : AnyNDArray} {dt : DType} {f : a.dtype.type → dt.type}
    (h : DType.cast? a.dtype dt = some f) : a.astype? dt = .ok ⟨dt, a.arr.map f⟩ := by
  simp [astype?, h]

theorem astype?_isOk (a : AnyNDArray) (dt : DType) :
    (a.astype? dt).isOk = DType.castable a.dtype dt := by
  rw [← DType.isSome_cast?]
  unfold astype?
  split <;> simp_all [Except.isOk, Except.toBool]

theorem dtype_of_astype?_eq_ok {a b : AnyNDArray} {dt : DType} (h : a.astype? dt = .ok b) :
    b.dtype = dt := by
  unfold astype? at h
  split at h <;> simp at h
  rw [← h]

theorem shape_of_astype?_eq_ok {a b : AnyNDArray} {dt : DType} (h : a.astype? dt = .ok b) :
    b.shape = a.shape := by
  unfold astype? at h
  split at h <;> simp at h
  rw [← h]; rfl

/-- `astype!` is the result of `astype?` when it succeeds. -/
theorem astype!_eq {a b : AnyNDArray} {dt : DType} (h : a.astype? dt = .ok b) :
    a.astype! dt = b := by
  simp [astype!, h]

end AnyNDArray

end Numeric
