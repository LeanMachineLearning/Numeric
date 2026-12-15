/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.NDArray.Broadcast

/-!
# Arithmetic on arrays of any data types

`AnyNDArray.add? a b`, `sub?`, `mul?` and `div?` combine arrays of possibly different data types, as
NumPy's `np.add`, `np.subtract`, `np.multiply` and `np.divide`: both arrays are cast to a common data
type, then combined entry by entry after broadcasting.

* The common data type of `add?`, `sub?` and `mul?` is `DType.resultType a.dtype b.dtype`. On
  booleans, `+` is the logical or and `*` the logical and; NumPy rejects `-` on booleans, and so does
  `sub?`. Integer arithmetic wraps around.
* `div?` is true division: the common data type is `DType.divResultType a.dtype b.dtype`, which
  replaces booleans and integers by `float64`.
-/

@[expose] public section

namespace Numeric

namespace DType

/-- The data type of NumPy's true division of arrays of data types `a` and `b`: the promoted type,
or `float64` if it is `bool` or an integer type. -/
def divResultType (a b : DType) : DType :=
  match (resultType a b).kind with
  | .bool | .int | .uint => .float64
  | _ => resultType a b

theorem canCast_divResultType_left (a b : DType) : canCast a (divResultType a b) := by
  cases a <;> cases b <;> decide

theorem canCast_divResultType_right (a b : DType) : canCast b (divResultType a b) := by
  cases a <;> cases b <;> decide

/-- Addition of entries of data type `dt`, as NumPy's `np.add`: the logical or on booleans. -/
def add : (dt : DType) → dt.type → dt.type → dt.type
  | .bool => (· || ·)
  | .int8 => (· + ·)
  | .int16 => (· + ·)
  | .int32 => (· + ·)
  | .int64 => (· + ·)
  | .uint8 => (· + ·)
  | .uint16 => (· + ·)
  | .uint32 => (· + ·)
  | .uint64 => (· + ·)
  | .float32 => (· + ·)
  | .float64 => (· + ·)
  | .complex64 => (· + ·)
  | .complex128 => (· + ·)

/-- Subtraction of entries of data type `dt`, as NumPy's `np.subtract`; `none` for booleans. -/
def sub? : (dt : DType) → Option (dt.type → dt.type → dt.type)
  | .bool => none
  | .int8 => some (· - ·)
  | .int16 => some (· - ·)
  | .int32 => some (· - ·)
  | .int64 => some (· - ·)
  | .uint8 => some (· - ·)
  | .uint16 => some (· - ·)
  | .uint32 => some (· - ·)
  | .uint64 => some (· - ·)
  | .float32 => some (· - ·)
  | .float64 => some (· - ·)
  | .complex64 => some (· - ·)
  | .complex128 => some (· - ·)

/-- Multiplication of entries of data type `dt`, as NumPy's `np.multiply`: the logical and on
booleans. -/
def mul : (dt : DType) → dt.type → dt.type → dt.type
  | .bool => (· && ·)
  | .int8 => (· * ·)
  | .int16 => (· * ·)
  | .int32 => (· * ·)
  | .int64 => (· * ·)
  | .uint8 => (· * ·)
  | .uint16 => (· * ·)
  | .uint32 => (· * ·)
  | .uint64 => (· * ·)
  | .float32 => (· * ·)
  | .float64 => (· * ·)
  | .complex64 => (· * ·)
  | .complex128 => (· * ·)

/-- Division of entries of a floating-point or complex data type `dt`; `none` for the other types,
which `AnyNDArray.div?` never divides in. -/
def div? : (dt : DType) → Option (dt.type → dt.type → dt.type)
  | .float32 => some (· / ·)
  | .float64 => some (· / ·)
  | .complex64 => some (· / ·)
  | .complex128 => some (· / ·)
  | _ => none

theorem isSome_div?_divResultType (a b : DType) : (div? (divResultType a b)).isSome := by
  cases a <;> cases b <;> rfl

end DType

namespace AnyNDArray

/-- Casts `a` and `b` to the data type `dt` and combines them entry by entry with `f`, after
broadcasting them to their common shape; fails if a cast is not allowed or the shapes do not
broadcast together. -/
def zipWithCast? (dt : DType) (f : dt.type → dt.type → dt.type) (a b : AnyNDArray) :
    Except String AnyNDArray :=
  match DType.cast? a.dtype dt, DType.cast? b.dtype dt with
  | some ca, some cb =>
    match NDArray.zipWith? (fun x y => f (ca x) (cb y)) a.arr b.arr with
    | some c => .ok ⟨dt, c⟩
    | none => .error s!"shapes {a.shape} and {b.shape} do not broadcast together"
  | _, _ => .error s!"cannot cast {a.dtype} and {b.dtype} to {dt}"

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

/-- Addition with promotion and broadcasting, as NumPy's `np.add`. -/
def add? (a b : AnyNDArray) : Except String AnyNDArray :=
  zipWithCast? _ (DType.resultType a.dtype b.dtype).add a b

/-- Subtraction with promotion and broadcasting, as NumPy's `np.subtract`. Fails on two boolean
arrays, as NumPy. -/
def sub? (a b : AnyNDArray) : Except String AnyNDArray :=
  match (DType.resultType a.dtype b.dtype).sub? with
  | some f => zipWithCast? _ f a b
  | none => .error "numpy boolean subtract, the `-` operator, is not supported"

/-- Multiplication with promotion and broadcasting, as NumPy's `np.multiply`. -/
def mul? (a b : AnyNDArray) : Except String AnyNDArray :=
  zipWithCast? _ (DType.resultType a.dtype b.dtype).mul a b

/-- True division with promotion and broadcasting, as NumPy's `np.divide`: booleans and integers are
divided as `float64`s. -/
def div? (a b : AnyNDArray) : Except String AnyNDArray :=
  match (DType.divResultType a.dtype b.dtype).div? with
  | some f => zipWithCast? _ f a b
  | none => .error "unreachable: true division in an integer type"

/-- The result, or a panic with the error message. -/
def getOrPanic : Except String AnyNDArray → AnyNDArray
  | .ok a => a
  | .error e => panic! e

/-- Addition with promotion and broadcasting, as NumPy's `np.add`. Panics if the shapes do not
broadcast together. -/
def add! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.add? b)

/-- Subtraction with promotion and broadcasting, as NumPy's `np.subtract`. Panics on two boolean
arrays, or if the shapes do not broadcast together. -/
def sub! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.sub? b)

/-- Multiplication with promotion and broadcasting, as NumPy's `np.multiply`. Panics if the shapes
do not broadcast together. -/
def mul! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.mul? b)

/-- True division with promotion and broadcasting, as NumPy's `np.divide`. Panics if the shapes do
not broadcast together. -/
def div! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.div? b)

instance : Add AnyNDArray := ⟨add!⟩
instance : Sub AnyNDArray := ⟨sub!⟩
instance : Mul AnyNDArray := ⟨mul!⟩
instance : Div AnyNDArray := ⟨div!⟩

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
        show _ = some (NDArray.zipWith _ _ _ _ _).shape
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
