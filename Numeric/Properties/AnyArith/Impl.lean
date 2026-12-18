/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyArith.Impl
import all Numeric.AnyArith.Impl
public import Numeric.Properties.AnyCast
public import Numeric.Properties.NDArray.Broadcast
import all Numeric.Cast
import all Numeric.AnyArith.Defs

/-!
# Properties of `Numeric.AnyArith.Impl`

The theorems that the `@[csimp]` theorems of `Numeric.AnyArith` use:

* `zipTyped_map`: `zipTyped` of the casts of two arrays is `NDArray.zipWith?` of the arrays, with the
  casts composed into the function;
* `withCast_eq`: `withCast` casts as `DType.cast?`;
* `anyNegative_eq`: the test of `negativeIntPower`;
* `DType.Comparison.eval_int64`, `DType.toInt_cast_int64`, …: the comparisons of booleans and
  integers in `Int64` and `UInt64` compare their values.
-/

public section

namespace Numeric

namespace AnyNDArray

/-- `zipTyped` of maps of two arrays is `NDArray.zipWith?` of the arrays, with the maps composed into
the function. -/
theorem zipTyped_map {α₁ α₂ β γ : Type} [Storage α₁] [Storage α₂] [Storage β] [Storage γ]
    (f : β → β → γ) (wrap : NDArray γ → AnyNDArray) (ca : α₁ → β) (cb : α₂ → β)
    (a : NDArray α₁) (b : NDArray α₂) :
    zipTyped f wrap (a.map ca) (b.map cb) =
      match NDArray.zipWith? (fun x y => f (ca x) (cb y)) a b with
      | some c => .ok (wrap c)
      | none => .error s!"shapes {a.shape} and {b.shape} do not broadcast together" := by
  unfold zipTyped
  split
  · rename_i r h
    have h' : broadcastShapes a.shape b.shape = some r := h
    rw [NDArray.zipWith?_eq _ _ _ h']
    split
    · rename_i hy
      dsimp only
      congr 2
      apply NDArray.ext (by simpa [NDArray.shape_zipWith] using hy.1)
      intro j h₁ h₂
      have hj : InBounds j a.shape := by simpa using h₁
      rw [NDArray.getElem_map, NDArray.getElem_zipWith]
      congr 1
      · exact (NDArray.getElem_map ca a j _).trans
          (congrArg ca (NDArray.getElem_congr (broadcastIndex_self hj).symm hj))
      · rw [NDArray.getElem_eq_toArray b]
        have hb : b.shape.size = 1 := hy.2
        have hk : Shape.flatIndex b.shape (broadcastIndex b.shape j) = 0 := by
          have := Shape.flatIndex_lt (inBounds_broadcastIndex
            (broadcastsTo_of_broadcastShapes h').2 (by rw [← hy.1]; exact hj))
          lia
        simp only [NDArray.toArray_map, Array.getElem_map, hk]
    · congr 2
      apply NDArray.ext (by simp [NDArray.shape_zipWith])
      intro j h₁ h₂
      rw [NDArray.getElem_zipWithSameShape, NDArray.getElem_zipWith]
      congr 1
      · exact (NDArray.getElem_broadcastIfNeeded _ _ _ j (by simpa using h₁)).trans
          (NDArray.getElem_map _ _ _ _)
      · exact (NDArray.getElem_broadcastIfNeeded _ _ _ j (by simpa using h₁)).trans
          (NDArray.getElem_map _ _ _ _)
  · rename_i h
    have h' : broadcastShapes a.shape b.shape = none := h
    rw [NDArray.zipWith?_eq_none _ _ _ h']
    rfl

theorem boolOr_eq : boolOr = (· || ·) := by
  funext x y
  cases x <;> cases y <;> rfl

theorem boolAnd_eq : boolAnd = (· && ·) := by
  funext x y
  cases x <;> cases y <;> rfl

/-- `noLoopError` is the error of `DType.noLoop`. -/
theorem noLoopError_eq (name : String) (a b : DType) :
    noLoopError name a b = match DType.noLoop name a b with
      | .error e => .error e
      | .ok _ => .error "unreachable" := by
  rfl

/-- `withCast` casts as `DType.cast?`. -/
theorem withCast_eq (d : DType) (a b : AnyNDArray)
    (k : NDArray d.type → NDArray d.type → Except String AnyNDArray) :
    withCast d a b k =
      match DType.cast? a.dtype d, DType.cast? b.dtype d with
      | some ca, some cb => k (a.arr.map ca) (b.arr.map cb)
      | _, _ => .error s!"cannot cast {a.dtype} and {b.dtype} to {d}" := by
  unfold withCast
  rw [castToD_eq, castToD_eq]
  cases DType.cast? a.dtype d <;> cases DType.cast? b.dtype d <;> rfl

/-- `anyNegative` is the test of `negativeIntPower`: whether an entry of `b` has a negative value. -/
theorem anyNegative_eq (b : AnyNDArray) :
    anyNegative b = match b.dtype.toInt? with
      | some f => b.arr.toList.any (f · < 0)
      | none => false := by
  obtain ⟨d, x⟩ := b
  cases d <;>
    first
    | rfl
    | (show _ = x.toArray.toList.any _
       rw [Array.any_toList]
       rfl)
    | (show false = x.toArray.toList.any _
       symm
       rw [List.any_eq_false]
       intro v _
       first | (simp; done) | (cases v <;> decide))

end AnyNDArray

namespace DType

/-- Comparisons of `Int64`s compare their values. -/
theorem Comparison.eval_int64 (op : Comparison) (u v : Int64) :
    op.eval u v = op.eval u.toInt v.toInt := by
  have heq : (u == v) = (u.toInt == v.toInt) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Int64.toInt_inj]
  cases op <;> simp [Comparison.eval, heq, bne, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]

/-- Comparisons of `UInt64`s compare their values. -/
theorem Comparison.eval_uint64 (op : Comparison) (u v : UInt64) :
    op.eval u v = op.eval (u.toNat : Int) (v.toNat : Int) := by
  have heq : (u == v) = ((u.toNat : Int) == (v.toNat : Int)) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Int.ofNat_inj, UInt64.toNat_inj]
  cases op <;> simp [Comparison.eval, heq, bne, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]

/-- The value of a `UInt64` below `2 ^ 63`, as an `Int64`. -/
theorem toInt_toInt64_of_lt (u : UInt64) (h : u.toNat < 2 ^ 63) : u.toInt64.toInt = u.toNat := by
  have : u.toInt64 = Int64.ofNat u.toNat := by
    apply Int64.toBitVec_inj.1
    simp [UInt64.toInt64]
    rfl
  rw [this, ← Int64.ofInt_eq_ofNat, Int64.toInt_ofInt_of_le (by lia) (by lia)]

/-- The casts to `int64` of the data types that `fitsInt64` keep the values of the entries. -/
theorem toInt_cast_int64 {s : DType} (hs : s.fitsInt64 = true) {c : s.type → Int64}
    (hc : cast? s .int64 = some c) {f : s.type → Int} (hf : s.toInt? = some f) (x : s.type) :
    (c x).toInt = f x := by
  cases s <;> simp [fitsInt64] at hs <;> simp only [cast?, toInt?, Option.some.injEq] at hc hf <;>
    subst hc hf
  · cases x <;> rfl
  · exact Int8.toInt_toInt64 x
  · exact Int16.toInt_toInt64 x
  · exact Int32.toInt_toInt64 x
  · rfl
  · exact toInt_toInt64_of_lt _ (by simp; have := x.toNat_lt; lia)
  · exact toInt_toInt64_of_lt _ (by simp; have := x.toNat_lt; lia)
  · exact toInt_toInt64_of_lt _ (by simp; have := x.toNat_lt; lia)

/-- The casts to `uint64` of the data types that `fitsUInt64` keep the values of the entries. -/
theorem toNat_cast_uint64 {s : DType} (hs : s.fitsUInt64 = true) {c : s.type → UInt64}
    (hc : cast? s .uint64 = some c) {f : s.type → Int} (hf : s.toInt? = some f) (x : s.type) :
    ((c x).toNat : Int) = f x := by
  cases s <;> simp [fitsUInt64] at hs <;> simp only [cast?, toInt?, Option.some.injEq] at hc hf <;>
    subst hc hf
  · cases x <;> rfl
  all_goals simp [AsType.cast, CastTarget.ofUInt64]

/-- The comparisons on booleans and integers compare the values exactly. -/
theorem compareLoop_of_toInt? {op : Comparison} {a b : DType} {fa : a.type → Int}
    {fb : b.type → Int} (ha : a.toInt? = some fa) (hb : b.toInt? = some fb) :
    compareLoop op a b = .ok ⟨.bool, fun x y => op.eval (fa x) (fb y)⟩ := by
  simp [compareLoop, ha, hb]

/-- The data types that `fitsInt64` cast to `int64`. -/
theorem isSome_cast?_int64_of_fitsInt64 {s : DType} (hs : s.fitsInt64 = true) :
    (cast? s .int64).isSome := by
  revert hs
  cases s <;> decide

/-- The data types that `fitsUInt64` cast to `uint64`. -/
theorem isSome_cast?_uint64_of_fitsUInt64 {s : DType} (hs : s.fitsUInt64 = true) :
    (cast? s .uint64).isSome := by
  revert hs
  cases s <;> decide

/-- The data types that `fitsInt64` have values. -/
theorem isSome_toInt?_of_fitsInt64 {s : DType} (hs : s.fitsInt64 = true) : s.toInt?.isSome := by
  cases s <;> simp_all [fitsInt64, toInt?]

/-- The data types that `fitsUInt64` have values. -/
theorem isSome_toInt?_of_fitsUInt64 {s : DType} (hs : s.fitsUInt64 = true) : s.toInt?.isSome := by
  cases s <;> simp_all [fitsUInt64, toInt?]

/-- When two data types are not both boolean or integer types, their promoted type is a
floating-point or complex type. -/
theorem resultType_of_toInt? {a b : DType} (h : ¬(a.toInt?.isSome ∧ b.toInt?.isSome)) :
    resultType a b = .float32 ∨ resultType a b = .float64 ∨ resultType a b = .complex64 ∨
      resultType a b = .complex128 := by
  revert h
  cases a <;> cases b <;> decide

end DType

end Numeric
