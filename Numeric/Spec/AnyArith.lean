/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyArith
import all Numeric.AnyArith
public import Numeric.Spec.Cast
public import Numeric.Spec.NDArray.Broadcast
import all Numeric.Cast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.AnyArith`

The theorems about the definitions of `Numeric.AnyArith`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.AnyArith`.
-/

public section


namespace Numeric

namespace DType

theorem canCast_divResultType_left (a b : DType) : canCast a (divResultType a b) := by
  cases a <;> cases b <;> decide

theorem canCast_divResultType_right (a b : DType) : canCast b (divResultType a b) := by
  cases a <;> cases b <;> decide

theorem isSome_div?_divResultType (a b : DType) : (div? (divResultType a b)).isSome := by
  cases a <;> cases b <;> rfl

end DType

namespace AnyNDArray

/-- The entries of the result of `zipWithCast?`, when the casts are allowed and the shapes broadcast
together. -/
theorem zipWithCast?_eq_ok {dt : DType} {f : dt.type → dt.type → dt.type} {a b : AnyNDArray}
    {ca : a.dtype.type → dt.type} {cb : b.dtype.type → dt.type} {r : Shape}
    (hca : DType.cast? a.dtype dt = some ca) (hcb : DType.cast? b.dtype dt = some cb)
    (h : broadcastShapes a.arr.shape b.arr.shape = some r) :
    zipWithCast? dt f a b = .ok ⟨dt, NDArray.zipWith (fun x y => f (ca x) (cb y)) a.arr b.arr r h⟩ := by
  simp [zipWithCast?, hca, hcb, NDArray.zipWith?_eq _ _ _ h]

theorem zipWithCast?_eq_error_of_broadcastShapes {dt : DType} {f : dt.type → dt.type → dt.type}
    {a b : AnyNDArray} (h : broadcastShapes a.arr.shape b.arr.shape = none) :
    (zipWithCast? dt f a b).isOk = false := by
  unfold zipWithCast?
  split
  · simp [NDArray.zipWith?_eq_none _ _ _ h, Except.isOk, Except.toBool]
  · rfl

theorem dtype_of_zipWithCast?_eq_ok {dt : DType} {f : dt.type → dt.type → dt.type}
    {a b c : AnyNDArray} (h : zipWithCast? dt f a b = .ok c) : c.dtype = dt := by
  unfold zipWithCast? at h
  split at h
  · split at h
    · simp at h; rw [← h]
    · simp at h
  · simp at h

theorem shape_of_zipWithCast?_eq_ok {dt : DType} {f : dt.type → dt.type → dt.type}
    {a b c : AnyNDArray} (h : zipWithCast? dt f a b = .ok c) :
    broadcastShapes a.shape b.shape = some c.shape := by
  unfold zipWithCast? at h
  split at h
  · split at h
    · rename_i c' hc
      simp at h
      rw [← h]
      unfold NDArray.zipWith? at hc
      split at hc
      · rename_i r hr
        simp at hc
        rw [← hc]
        simp only [AnyNDArray.shape]
        rw [NDArray.shape_zipWith]
        exact hr
      · simp at hc
    · simp at h
  · simp at h

/-- When both casts are allowed, `zipWithCast?` succeeds exactly when the shapes broadcast
together. -/
theorem zipWithCast?_isOk_iff {dt : DType} {f : dt.type → dt.type → dt.type} {a b : AnyNDArray}
    (ha : DType.castable a.dtype dt) (hb : DType.castable b.dtype dt) :
    (zipWithCast? dt f a b).isOk ↔ (broadcastShapes a.shape b.shape).isSome := by
  rw [← DType.isSome_cast?] at ha hb
  obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.1 hb
  cases h : broadcastShapes a.shape b.shape with
  | none => simp [zipWithCast?_eq_error_of_broadcastShapes h]
  | some r => simp [zipWithCast?_eq_ok hca hcb h, Except.isOk, Except.toBool]

/-- `add?` succeeds exactly when the shapes broadcast together. -/
theorem add?_isOk_iff (a b : AnyNDArray) :
    (a.add? b).isOk ↔ (broadcastShapes a.shape b.shape).isSome :=
  zipWithCast?_isOk_iff (DType.castable_of_canCast (DType.canCast_resultType_left _ _))
    (DType.castable_of_canCast (DType.canCast_resultType_right _ _))

/-- `mul?` succeeds exactly when the shapes broadcast together. -/
theorem mul?_isOk_iff (a b : AnyNDArray) :
    (a.mul? b).isOk ↔ (broadcastShapes a.shape b.shape).isSome :=
  zipWithCast?_isOk_iff (DType.castable_of_canCast (DType.canCast_resultType_left _ _))
    (DType.castable_of_canCast (DType.canCast_resultType_right _ _))

/-- `sub?` succeeds exactly when the arrays are not both boolean and the shapes broadcast
together. -/
theorem sub?_isOk_iff (a b : AnyNDArray) :
    (a.sub? b).isOk ↔ ¬(a.dtype = .bool ∧ b.dtype = .bool) ∧
      (broadcastShapes a.shape b.shape).isSome := by
  have hsub : ((DType.resultType a.dtype b.dtype).sub?).isSome ↔
      ¬(a.dtype = .bool ∧ b.dtype = .bool) := by
    cases ha : a.dtype <;> cases hb : b.dtype <;> simp [DType.resultType, DType.resultTypeAux,
      DType.kind, DType.Kind.rank, DType.bits, DType.itemsize, DType.intOfBits, DType.sub?]
  unfold sub?
  split
  · rename_i f hf
    rw [zipWithCast?_isOk_iff (DType.castable_of_canCast (DType.canCast_resultType_left _ _))
      (DType.castable_of_canCast (DType.canCast_resultType_right _ _))]
    simp only [hf, Option.isSome_some, true_iff] at hsub
    exact ⟨fun h => ⟨hsub, h⟩, fun h => h.2⟩
  · rename_i hf
    simp only [hf, Option.isSome_none, Bool.false_eq_true, false_iff, Classical.not_not] at hsub
    simp [hsub, Except.isOk, Except.toBool]

/-- `div?` succeeds exactly when the shapes broadcast together. -/
theorem div?_isOk_iff (a b : AnyNDArray) :
    (a.div? b).isOk ↔ (broadcastShapes a.shape b.shape).isSome := by
  unfold div?
  split
  · exact zipWithCast?_isOk_iff
      (DType.castable_of_canCast (DType.canCast_divResultType_left _ _))
      (DType.castable_of_canCast (DType.canCast_divResultType_right _ _))
  · rename_i hf
    have := DType.isSome_div?_divResultType a.dtype b.dtype
    simp [hf] at this

theorem dtype_of_add?_eq_ok {a b c : AnyNDArray} (h : a.add? b = .ok c) :
    c.dtype = DType.resultType a.dtype b.dtype :=
  dtype_of_zipWithCast?_eq_ok h

theorem shape_of_add?_eq_ok {a b c : AnyNDArray} (h : a.add? b = .ok c) :
    broadcastShapes a.shape b.shape = some c.shape :=
  shape_of_zipWithCast?_eq_ok h

theorem dtype_of_mul?_eq_ok {a b c : AnyNDArray} (h : a.mul? b = .ok c) :
    c.dtype = DType.resultType a.dtype b.dtype :=
  dtype_of_zipWithCast?_eq_ok h

theorem shape_of_mul?_eq_ok {a b c : AnyNDArray} (h : a.mul? b = .ok c) :
    broadcastShapes a.shape b.shape = some c.shape :=
  shape_of_zipWithCast?_eq_ok h

theorem dtype_of_sub?_eq_ok {a b c : AnyNDArray} (h : a.sub? b = .ok c) :
    c.dtype = DType.resultType a.dtype b.dtype := by
  unfold sub? at h
  split at h
  · exact dtype_of_zipWithCast?_eq_ok h
  · simp at h

theorem shape_of_sub?_eq_ok {a b c : AnyNDArray} (h : a.sub? b = .ok c) :
    broadcastShapes a.shape b.shape = some c.shape := by
  unfold sub? at h
  split at h
  · exact shape_of_zipWithCast?_eq_ok h
  · simp at h

theorem dtype_of_div?_eq_ok {a b c : AnyNDArray} (h : a.div? b = .ok c) :
    c.dtype = DType.divResultType a.dtype b.dtype := by
  unfold div? at h
  split at h
  · exact dtype_of_zipWithCast?_eq_ok h
  · simp at h

theorem shape_of_div?_eq_ok {a b c : AnyNDArray} (h : a.div? b = .ok c) :
    broadcastShapes a.shape b.shape = some c.shape := by
  unfold div? at h
  split at h
  · exact shape_of_zipWithCast?_eq_ok h
  · simp at h

end AnyNDArray

end Numeric
