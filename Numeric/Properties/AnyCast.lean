/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyCast
import all Numeric.AnyCast
public import Numeric.Properties.Cast

/-!
# Properties of `Numeric.AnyCast`

The theorems about `AnyNDArray.astype?` and `AnyNDArray.astype!`: when they succeed, and the data
type, the shape and the entries of their results.
-/

public section

namespace Numeric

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
