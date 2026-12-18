/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyArith
import all Numeric.AnyArith
public import Numeric.Properties.Cast
public import Numeric.Properties.NDArray.Broadcast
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

/-- `add?` adds in the promoted type of the two arrays, after casting both to it, with broadcasting. -/
theorem add?_eq (a b : AnyNDArray) :
    a.add? b = zipWithCast? _ (DType.resultType a.dtype b.dtype).add a b := by
  rfl

/-- `sub?` subtracts in the promoted type of the two arrays, after casting both to it, with
broadcasting; it fails on booleans, which have no subtraction. -/
theorem sub?_eq (a b : AnyNDArray) :
    a.sub? b = match (DType.resultType a.dtype b.dtype).sub? with
      | some f => zipWithCast? _ f a b
      | none => .error "numpy boolean subtract, the `-` operator, is not supported" := by
  rfl

/-- `mul?` multiplies in the promoted type of the two arrays, after casting both to it, with
broadcasting. -/
theorem mul?_eq (a b : AnyNDArray) :
    a.mul? b = zipWithCast? _ (DType.resultType a.dtype b.dtype).mul a b := by
  rfl

/-- `div?` divides in the type of true division of the two arrays (`float64` for booleans and
integers), after casting both to it, with broadcasting. -/
theorem div?_eq (a b : AnyNDArray) :
    a.div? b = match (DType.divResultType a.dtype b.dtype).div? with
      | some f => zipWithCast? _ f a b
      | none => .error "unreachable: true division in an integer type" := by
  rfl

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

/-! ### The other binary functions -/

namespace DType

/-- Comparisons succeed on every pair of data types, with a boolean result. -/
theorem compareLoop_eq_ok (op : Comparison) (a b : DType) :
    ∃ f, compareLoop op a b = .ok ⟨.bool, f⟩ := by
  cases a <;> cases b <;> exact ⟨_, rfl⟩

/-- Logical functions succeed on every pair of data types, with a boolean result. -/
theorem logicalLoop_eq_ok (g : Bool → Bool → Bool) (a b : DType) :
    ∃ f, logicalLoop g a b = .ok ⟨.bool, f⟩ := by
  cases a <;> cases b <;> exact ⟨_, rfl⟩

/-- `maximum` and `minimum` succeed on every pair of data types, in the promoted type. -/
theorem extremumLoop_eq_ok (isMax : Bool) (a b : DType) :
    ∃ f, extremumLoop isMax a b = .ok ⟨resultType a b, f⟩ := by
  cases a <;> cases b <;> exact ⟨_, rfl⟩

/-- The comparisons on booleans and integers compare the values exactly. -/
theorem compareLoop_of_toInt? {op : Comparison} {a b : DType} {fa : a.type → Int}
    {fb : b.type → Int} (ha : a.toInt? = some fa) (hb : b.toInt? = some fb) :
    compareLoop op a b = .ok ⟨.bool, fun x y => op.eval (fa x) (fb y)⟩ := by
  simp [compareLoop, ha, hb]

end DType

namespace AnyNDArray

/-- The result of `apply2?`, when the loop accepts the data types and the shapes broadcast
together: the entries are combined by the loop's function (`NDArray.getElem_zipWith`). -/
theorem apply2?_eq_ok {loop : DType.BinaryLoop} {a b : AnyNDArray} {out : DType}
    {f : a.dtype.type → b.dtype.type → out.type} {r : Shape}
    (hl : loop a.dtype b.dtype = .ok ⟨out, f⟩) (h : broadcastShapes a.arr.shape b.arr.shape = some r) :
    apply2? loop a b = .ok ⟨out, NDArray.zipWith f a.arr b.arr r h⟩ := by
  simp [apply2?, hl, NDArray.zipWith?_eq _ _ _ h]

/-- `apply2?` fails with the loop's error when the loop rejects the data types. -/
theorem apply2?_eq_error {loop : DType.BinaryLoop} {a b : AnyNDArray} {e : String}
    (hl : loop a.dtype b.dtype = .error e) : apply2? loop a b = .error e := by
  simp [apply2?, hl]

/-- `apply2?` succeeds exactly when the loop accepts the data types and the shapes broadcast
together. -/
theorem apply2?_isOk_iff (loop : DType.BinaryLoop) (a b : AnyNDArray) :
    (apply2? loop a b).isOk ↔ (loop a.dtype b.dtype).isOk ∧
      (broadcastShapes a.shape b.shape).isSome := by
  unfold apply2?
  cases hl : loop a.dtype b.dtype with
  | error e => simp [Except.isOk, Except.toBool]
  | ok p =>
    obtain ⟨out, f⟩ := p
    cases h : broadcastShapes a.arr.shape b.arr.shape with
    | none =>
      simp [NDArray.zipWith?_eq_none _ _ _ h, Except.isOk, Except.toBool, AnyNDArray.shape, h]
    | some r =>
      simp [NDArray.zipWith?_eq _ _ _ h, Except.isOk, Except.toBool, AnyNDArray.shape, h]

/-- The data type of the result of `apply2?` is the one the loop chooses. -/
theorem dtype_of_apply2?_eq_ok {loop : DType.BinaryLoop} {a b c : AnyNDArray}
    (h : apply2? loop a b = .ok c) : ∃ f, loop a.dtype b.dtype = .ok ⟨c.dtype, f⟩ := by
  unfold apply2? at h
  split at h
  · simp at h
  · rename_i out f hl
    split at h
    · simp at h
      subst h
      exact ⟨f, hl⟩
    · simp at h

/-- The shape of the result of `apply2?` is the broadcast shape. -/
theorem shape_of_apply2?_eq_ok {loop : DType.BinaryLoop} {a b c : AnyNDArray}
    (h : apply2? loop a b = .ok c) : broadcastShapes a.shape b.shape = some c.shape := by
  unfold apply2? at h
  split at h
  · simp at h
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

theorem floorDivide?_eq (a b : AnyNDArray) : a.floorDivide? b = apply2? DType.floorDivideLoop a b :=
  by rfl
theorem remainder?_eq (a b : AnyNDArray) : a.remainder? b = apply2? DType.remainderLoop a b := by
  rfl
theorem maximum?_eq (a b : AnyNDArray) : a.maximum? b = apply2? (DType.extremumLoop true) a b := by
  rfl
theorem minimum?_eq (a b : AnyNDArray) : a.minimum? b = apply2? (DType.extremumLoop false) a b := by
  rfl
theorem atan2?_eq (a b : AnyNDArray) :
    a.atan2? b = apply2? (DType.floatLoop "arctan2" FloatOps.atan2) a b := by rfl
theorem hypot?_eq (a b : AnyNDArray) :
    a.hypot? b = apply2? (DType.floatLoop "hypot" FloatOps.hypot) a b := by rfl
theorem copysign?_eq (a b : AnyNDArray) :
    a.copysign? b = apply2? (DType.floatLoop "copysign" FloatOps.copysign) a b := by rfl
theorem nextafter?_eq (a b : AnyNDArray) :
    a.nextafter? b = apply2? (DType.floatLoop "nextafter" FloatOps.nextafter) a b := by rfl
theorem logaddexp?_eq (a b : AnyNDArray) :
    a.logaddexp? b = apply2? (DType.floatLoop "logaddexp" FloatOps.logaddexp) a b := by rfl
theorem compare?_eq (op : DType.Comparison) (a b : AnyNDArray) :
    compare? op a b = apply2? (DType.compareLoop op) a b := by rfl
theorem equal?_eq (a b : AnyNDArray) : a.equal? b = compare? .equal a b := by rfl
theorem notEqual?_eq (a b : AnyNDArray) : a.notEqual? b = compare? .notEqual a b := by rfl
theorem less?_eq (a b : AnyNDArray) : a.less? b = compare? .less a b := by rfl
theorem lessEqual?_eq (a b : AnyNDArray) : a.lessEqual? b = compare? .lessEqual a b := by rfl
theorem greater?_eq (a b : AnyNDArray) : a.greater? b = compare? .greater a b := by rfl
theorem greaterEqual?_eq (a b : AnyNDArray) : a.greaterEqual? b = compare? .greaterEqual a b := by
  rfl
theorem bitwiseAnd?_eq (a b : AnyNDArray) :
    a.bitwiseAnd? b = apply2? (DType.bitLoop "bitwise_and" BitOps.bitwiseAnd) a b := by rfl
theorem bitwiseOr?_eq (a b : AnyNDArray) :
    a.bitwiseOr? b = apply2? (DType.bitLoop "bitwise_or" BitOps.bitwiseOr) a b := by rfl
theorem bitwiseXor?_eq (a b : AnyNDArray) :
    a.bitwiseXor? b = apply2? (DType.bitLoop "bitwise_xor" BitOps.bitwiseXor) a b := by rfl
theorem bitwiseLeftShift?_eq (a b : AnyNDArray) :
    a.bitwiseLeftShift? b = apply2? (DType.shiftLoop "left_shift" ShiftOps.leftShift) a b := by rfl
theorem bitwiseRightShift?_eq (a b : AnyNDArray) :
    a.bitwiseRightShift? b = apply2? (DType.shiftLoop "right_shift" ShiftOps.rightShift) a b := by
  rfl
theorem logicalAnd?_eq (a b : AnyNDArray) :
    a.logicalAnd? b = apply2? (DType.logicalLoop (· && ·)) a b := by rfl
theorem logicalOr?_eq (a b : AnyNDArray) :
    a.logicalOr? b = apply2? (DType.logicalLoop (· || ·)) a b := by rfl
theorem logicalXor?_eq (a b : AnyNDArray) : a.logicalXor? b = apply2? (DType.logicalLoop xor) a b :=
  by rfl

theorem negativeIntPower_eq (b c : AnyNDArray) : negativeIntPower b c =
    match b.dtype.toInt? with
    | some f => c.dtype.kind == .int && 0 < c.shape.size && b.arr.toList.any (f · < 0)
    | none => false := by rfl

/-- `pow?` is `apply2? DType.powLoop`, except that it fails on negative integer exponents. -/
theorem pow?_eq (a b : AnyNDArray) : a.pow? b =
    match apply2? DType.powLoop a b with
    | .ok c => if negativeIntPower b c then .error "Integers to negative integer powers are not allowed."
      else .ok c
    | .error e => .error e := by rfl

/-- Comparisons succeed exactly when the shapes broadcast together, with a boolean result. -/
theorem compare?_isOk_iff (op : DType.Comparison) (a b : AnyNDArray) :
    (compare? op a b).isOk ↔ (broadcastShapes a.shape b.shape).isSome := by
  obtain ⟨f, hf⟩ := DType.compareLoop_eq_ok op a.dtype b.dtype
  rw [compare?_eq, apply2?_isOk_iff, hf]
  simp [Except.isOk, Except.toBool]

theorem dtype_of_compare?_eq_ok {op : DType.Comparison} {a b c : AnyNDArray}
    (h : compare? op a b = .ok c) : c.dtype = .bool := by
  obtain ⟨f, hf⟩ := dtype_of_apply2?_eq_ok h
  obtain ⟨g, hg⟩ := DType.compareLoop_eq_ok op a.dtype b.dtype
  rw [hg] at hf
  simp only [Except.ok.injEq, Sigma.mk.injEq] at hf
  exact hf.1.symm

/-- Logical functions succeed exactly when the shapes broadcast together, with a boolean result. -/
theorem logicalAnd?_isOk_iff (a b : AnyNDArray) :
    (a.logicalAnd? b).isOk ↔ (broadcastShapes a.shape b.shape).isSome := by
  obtain ⟨f, hf⟩ := DType.logicalLoop_eq_ok (· && ·) a.dtype b.dtype
  rw [logicalAnd?_eq, apply2?_isOk_iff, hf]
  simp [Except.isOk, Except.toBool]

/-- `maximum?` succeeds exactly when the shapes broadcast together, in the promoted type. -/
theorem maximum?_isOk_iff (a b : AnyNDArray) :
    (a.maximum? b).isOk ↔ (broadcastShapes a.shape b.shape).isSome := by
  obtain ⟨f, hf⟩ := DType.extremumLoop_eq_ok true a.dtype b.dtype
  rw [maximum?_eq, apply2?_isOk_iff, hf]
  simp [Except.isOk, Except.toBool]

/-- `minimum?` succeeds exactly when the shapes broadcast together, in the promoted type. -/
theorem minimum?_isOk_iff (a b : AnyNDArray) :
    (a.minimum? b).isOk ↔ (broadcastShapes a.shape b.shape).isSome := by
  obtain ⟨f, hf⟩ := DType.extremumLoop_eq_ok false a.dtype b.dtype
  rw [minimum?_eq, apply2?_isOk_iff, hf]
  simp [Except.isOk, Except.toBool]

/-! ### The panicking versions

Each `f!` is `getOrPanic` of `f?`: it returns the array `f?` returns when `f?` succeeds. -/

/-- `getOrPanic` returns the array of a success. -/
@[simp] theorem getOrPanic_ok (a : AnyNDArray) : getOrPanic (.ok a) = a := by rfl

/-- `add!` is the result of `add?` when it succeeds. -/
theorem add!_eq {a b r : AnyNDArray} (h : a.add? b = .ok r) : a.add! b = r := by
  simp [add!, h]

/-- `sub!` is the result of `sub?` when it succeeds. -/
theorem sub!_eq {a b r : AnyNDArray} (h : a.sub? b = .ok r) : a.sub! b = r := by
  simp [sub!, h]

/-- `mul!` is the result of `mul?` when it succeeds. -/
theorem mul!_eq {a b r : AnyNDArray} (h : a.mul? b = .ok r) : a.mul! b = r := by
  simp [mul!, h]

/-- `div!` is the result of `div?` when it succeeds. -/
theorem div!_eq {a b r : AnyNDArray} (h : a.div? b = .ok r) : a.div! b = r := by
  simp [div!, h]

/-- `floorDivide!` is the result of `floorDivide?` when it succeeds. -/
theorem floorDivide!_eq {a b r : AnyNDArray} (h : a.floorDivide? b = .ok r) : a.floorDivide! b = r := by
  simp [floorDivide!, h]

/-- `remainder!` is the result of `remainder?` when it succeeds. -/
theorem remainder!_eq {a b r : AnyNDArray} (h : a.remainder? b = .ok r) : a.remainder! b = r := by
  simp [remainder!, h]

/-- `pow!` is the result of `pow?` when it succeeds. -/
theorem pow!_eq {a b r : AnyNDArray} (h : a.pow? b = .ok r) : a.pow! b = r := by
  simp [pow!, h]

/-- `maximum!` is the result of `maximum?` when it succeeds. -/
theorem maximum!_eq {a b r : AnyNDArray} (h : a.maximum? b = .ok r) : a.maximum! b = r := by
  simp [maximum!, h]

/-- `minimum!` is the result of `minimum?` when it succeeds. -/
theorem minimum!_eq {a b r : AnyNDArray} (h : a.minimum? b = .ok r) : a.minimum! b = r := by
  simp [minimum!, h]

/-- `atan2!` is the result of `atan2?` when it succeeds. -/
theorem atan2!_eq {a b r : AnyNDArray} (h : a.atan2? b = .ok r) : a.atan2! b = r := by
  simp [atan2!, h]

/-- `hypot!` is the result of `hypot?` when it succeeds. -/
theorem hypot!_eq {a b r : AnyNDArray} (h : a.hypot? b = .ok r) : a.hypot! b = r := by
  simp [hypot!, h]

/-- `copysign!` is the result of `copysign?` when it succeeds. -/
theorem copysign!_eq {a b r : AnyNDArray} (h : a.copysign? b = .ok r) : a.copysign! b = r := by
  simp [copysign!, h]

/-- `nextafter!` is the result of `nextafter?` when it succeeds. -/
theorem nextafter!_eq {a b r : AnyNDArray} (h : a.nextafter? b = .ok r) : a.nextafter! b = r := by
  simp [nextafter!, h]

/-- `logaddexp!` is the result of `logaddexp?` when it succeeds. -/
theorem logaddexp!_eq {a b r : AnyNDArray} (h : a.logaddexp? b = .ok r) : a.logaddexp! b = r := by
  simp [logaddexp!, h]

/-- `equal!` is the result of `equal?` when it succeeds. -/
theorem equal!_eq {a b r : AnyNDArray} (h : a.equal? b = .ok r) : a.equal! b = r := by
  simp [equal!, h]

/-- `notEqual!` is the result of `notEqual?` when it succeeds. -/
theorem notEqual!_eq {a b r : AnyNDArray} (h : a.notEqual? b = .ok r) : a.notEqual! b = r := by
  simp [notEqual!, h]

/-- `less!` is the result of `less?` when it succeeds. -/
theorem less!_eq {a b r : AnyNDArray} (h : a.less? b = .ok r) : a.less! b = r := by
  simp [less!, h]

/-- `lessEqual!` is the result of `lessEqual?` when it succeeds. -/
theorem lessEqual!_eq {a b r : AnyNDArray} (h : a.lessEqual? b = .ok r) : a.lessEqual! b = r := by
  simp [lessEqual!, h]

/-- `greater!` is the result of `greater?` when it succeeds. -/
theorem greater!_eq {a b r : AnyNDArray} (h : a.greater? b = .ok r) : a.greater! b = r := by
  simp [greater!, h]

/-- `greaterEqual!` is the result of `greaterEqual?` when it succeeds. -/
theorem greaterEqual!_eq {a b r : AnyNDArray} (h : a.greaterEqual? b = .ok r) : a.greaterEqual! b = r := by
  simp [greaterEqual!, h]

/-- `bitwiseAnd!` is the result of `bitwiseAnd?` when it succeeds. -/
theorem bitwiseAnd!_eq {a b r : AnyNDArray} (h : a.bitwiseAnd? b = .ok r) : a.bitwiseAnd! b = r := by
  simp [bitwiseAnd!, h]

/-- `bitwiseOr!` is the result of `bitwiseOr?` when it succeeds. -/
theorem bitwiseOr!_eq {a b r : AnyNDArray} (h : a.bitwiseOr? b = .ok r) : a.bitwiseOr! b = r := by
  simp [bitwiseOr!, h]

/-- `bitwiseXor!` is the result of `bitwiseXor?` when it succeeds. -/
theorem bitwiseXor!_eq {a b r : AnyNDArray} (h : a.bitwiseXor? b = .ok r) : a.bitwiseXor! b = r := by
  simp [bitwiseXor!, h]

/-- `bitwiseLeftShift!` is the result of `bitwiseLeftShift?` when it succeeds. -/
theorem bitwiseLeftShift!_eq {a b r : AnyNDArray} (h : a.bitwiseLeftShift? b = .ok r) : a.bitwiseLeftShift! b = r := by
  simp [bitwiseLeftShift!, h]

/-- `bitwiseRightShift!` is the result of `bitwiseRightShift?` when it succeeds. -/
theorem bitwiseRightShift!_eq {a b r : AnyNDArray} (h : a.bitwiseRightShift? b = .ok r) : a.bitwiseRightShift! b = r := by
  simp [bitwiseRightShift!, h]

/-- `logicalAnd!` is the result of `logicalAnd?` when it succeeds. -/
theorem logicalAnd!_eq {a b r : AnyNDArray} (h : a.logicalAnd? b = .ok r) : a.logicalAnd! b = r := by
  simp [logicalAnd!, h]

/-- `logicalOr!` is the result of `logicalOr?` when it succeeds. -/
theorem logicalOr!_eq {a b r : AnyNDArray} (h : a.logicalOr? b = .ok r) : a.logicalOr! b = r := by
  simp [logicalOr!, h]

/-- `logicalXor!` is the result of `logicalXor?` when it succeeds. -/
theorem logicalXor!_eq {a b r : AnyNDArray} (h : a.logicalXor? b = .ok r) : a.logicalXor! b = r := by
  simp [logicalXor!, h]

end AnyNDArray

end Numeric
