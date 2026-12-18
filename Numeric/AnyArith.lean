/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyArith.Defs
public import Numeric.AnyArith.Impl
public import Numeric.Properties.AnyArith.Impl
public import Numeric.Cast
public import Numeric.Properties.Cast
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.Scalar.Complex
import all Numeric.Cast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.AnyArith.Impl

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

The data types in which NumPy computes each function, and the operations on the entries of each data
type, are in `Numeric.AnyArith.Defs`.

## Computation

The functions on arrays of any data types are specifications: `zipWithCast?` and `apply2?` cast and
combine the entries at the type `dt.type` of a data type `dt` known when the program runs, which
compiles once for every data type, with boxed entries and indirect calls. Their code, the twins of
`Numeric.AnyArith.Impl` (`add?Impl`, …), branches on the data types and runs a loop compiled for each;
the `@[csimp]` theorems (`add?_eq_add?Impl`, …) substitute them, from `zipWithCast?_eq_withCast` and
`apply2?_eq_withCast`.
-/

public section

namespace Numeric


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

/-- `zipWithCast? dt f` is the cast to `dt` of `withCast` followed by a function `k` that combines the
casts as `zipTyped f`: the form of the twins. -/
theorem zipWithCast?_eq_withCast {dt : DType} {f : dt.type → dt.type → dt.type} (a b : AnyNDArray)
    {k : NDArray dt.type → NDArray dt.type → Except String AnyNDArray}
    (hk : ∀ x y, k x y = zipTyped f (fun c => ⟨dt, c⟩) x y) :
    zipWithCast? dt f a b = withCast dt a b k := by
  rw [withCast_eq]
  unfold zipWithCast?
  cases DType.cast? a.dtype dt <;> cases DType.cast? b.dtype dt <;> try rfl
  dsimp only
  rw [hk, zipTyped_map]
  split <;> rename_i h <;> rw [h] <;> rfl

/-- Addition with promotion and broadcasting, as NumPy's `np.add`. This is the specification; the
code is `add?Impl` (`add?_eq_add?Impl`). -/
noncomputable def add? (a b : AnyNDArray) : Except String AnyNDArray :=
  zipWithCast? _ (DType.resultType a.dtype b.dtype).add a b

theorem addTyped_eq (d : DType) (x y : NDArray d.type) :
    addTyped d x y = zipTyped d.add (fun c => ⟨d, c⟩) x y := by
  cases d <;> first | rfl | (simp only [addTyped, boolOr_eq]; rfl)

/-- The code of `add?` computes `add?`. -/
@[csimp] theorem add?_eq_add?Impl : @add? = @add?Impl := by
  funext a b
  exact zipWithCast?_eq_withCast a b (addTyped_eq _)

/-- Subtraction with promotion and broadcasting, as NumPy's `np.subtract`. Fails on two boolean
arrays, as NumPy. This is the specification; the code is `sub?Impl` (`sub?_eq_sub?Impl`). -/
noncomputable def sub? (a b : AnyNDArray) : Except String AnyNDArray :=
  match (DType.resultType a.dtype b.dtype).sub? with
  | some f => zipWithCast? _ f a b
  | none => .error "numpy boolean subtract, the `-` operator, is not supported"

theorem subTyped_eq {d : DType} {f : d.type → d.type → d.type} (hf : d.sub? = some f)
    (x y : NDArray d.type) : subTyped d x y = zipTyped f (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.sub?, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;> rfl

/-- The code of `sub?` computes `sub?`. -/
@[csimp] theorem sub?_eq_sub?Impl : @sub? = @sub?Impl := by
  funext a b
  unfold sub? sub?Impl
  dsimp only
  split
  · rename_i f hf
    rw [hf]
    exact zipWithCast?_eq_withCast a b (subTyped_eq hf)
  · rename_i hf
    rw [hf]

/-- Multiplication with promotion and broadcasting, as NumPy's `np.multiply`. This is the
specification; the code is `mul?Impl` (`mul?_eq_mul?Impl`). -/
noncomputable def mul? (a b : AnyNDArray) : Except String AnyNDArray :=
  zipWithCast? _ (DType.resultType a.dtype b.dtype).mul a b

theorem mulTyped_eq (d : DType) (x y : NDArray d.type) :
    mulTyped d x y = zipTyped d.mul (fun c => ⟨d, c⟩) x y := by
  cases d <;> first | rfl | (simp only [mulTyped, boolAnd_eq]; rfl)

/-- The code of `mul?` computes `mul?`. -/
@[csimp] theorem mul?_eq_mul?Impl : @mul? = @mul?Impl := by
  funext a b
  exact zipWithCast?_eq_withCast a b (mulTyped_eq _)

/-- True division with promotion and broadcasting, as NumPy's `np.divide`: booleans and integers are
divided as `float64`s. This is the specification; the code is `div?Impl` (`div?_eq_div?Impl`). -/
noncomputable def div? (a b : AnyNDArray) : Except String AnyNDArray :=
  match (DType.divResultType a.dtype b.dtype).div? with
  | some f => zipWithCast? _ f a b
  | none => .error "unreachable: true division in an integer type"

theorem divTyped_eq {d : DType} {f : d.type → d.type → d.type} (hf : d.div? = some f)
    (x y : NDArray d.type) : divTyped d x y = zipTyped f (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.div?, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;> rfl

/-- The code of `div?` computes `div?`. -/
@[csimp] theorem div?_eq_div?Impl : @div? = @div?Impl := by
  funext a b
  unfold div? div?Impl
  dsimp only
  split
  · rename_i f hf
    rw [hf]
    exact zipWithCast?_eq_withCast a b (divTyped_eq hf)
  · rename_i hf
    rw [hf]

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

end AnyNDArray

/-! ### The other binary functions, with NumPy's type resolution -/


namespace AnyNDArray

/-- Combines `a` and `b` entry by entry with the function that `loop` chooses for their data types,
after broadcasting them to their common shape; fails if `loop` fails (NumPy's type resolution) or if
the shapes do not broadcast together. -/
def apply2? (loop : DType.BinaryLoop) (a b : AnyNDArray) : Except String AnyNDArray :=
  match loop a.dtype b.dtype with
  | .error e => .error e
  | .ok ⟨out, f⟩ =>
    match NDArray.zipWith? f a.arr b.arr with
    | some c => .ok ⟨out, c⟩
    | none => .error s!"shapes {a.shape} and {b.shape} do not broadcast together"

/-- `apply2? loop`, for a loop that casts both arrays to `d` and combines the casts with `f` into
entries of data type `out` (`DType.BinaryLoop.viaCast`), is the cast to `d` of `withCast` followed by
a function `k` that combines the casts as `zipTyped f`: the form of the twins. -/
theorem apply2?_eq_withCast {loop : DType.BinaryLoop} {a b : AnyNDArray} {d out : DType}
    {f : d.type → d.type → out.type}
    (hl : loop a.dtype b.dtype = DType.BinaryLoop.viaCast d out f a.dtype b.dtype)
    {k : NDArray d.type → NDArray d.type → Except String AnyNDArray}
    (hk : ∀ x y, k x y = zipTyped f (fun c => ⟨out, c⟩) x y) :
    apply2? loop a b = withCast d a b k := by
  rw [withCast_eq]
  unfold apply2?
  rw [hl]
  unfold DType.BinaryLoop.viaCast
  cases DType.cast? a.dtype d <;> cases DType.cast? b.dtype d <;> try rfl
  dsimp only
  rw [hk, zipTyped_map]
  split <;> rename_i h <;> rw [h] <;> rfl

/-- NumPy's `floor_divide` with promotion and broadcasting (`DType.floorDivideLoop`). This is the
specification; the code is `floorDivide?Impl` (`floorDivide?_eq_floorDivide?Impl`). -/
noncomputable def floorDivide? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? DType.floorDivideLoop a b

theorem floorDivideTyped_eq {d : DType} {inst : NumOps d.type} (h : d.numOps? = some inst)
    (x y : NDArray d.type) :
    floorDivideTyped d x y = zipTyped (@NumOps.floorDivide _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.numOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The code of `floorDivide?` computes `floorDivide?`. -/
@[csimp] theorem floorDivide?_eq_floorDivide?Impl : @floorDivide? = @floorDivide?Impl := by
  funext a b
  unfold floorDivide? floorDivide?Impl
  dsimp only
  split
  · rename_i inst h
    exact apply2?_eq_withCast (by simp only [DType.floorDivideLoop, h]) (floorDivideTyped_eq h)
  · rename_i h
    unfold apply2? DType.floorDivideLoop
    rw [h]
    rfl

/-- NumPy's `remainder` with promotion and broadcasting (`DType.remainderLoop`). This is the
specification; the code is `remainder?Impl` (`remainder?_eq_remainder?Impl`). -/
noncomputable def remainder? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? DType.remainderLoop a b

theorem remainderTyped_eq {d : DType} {inst : NumOps d.type} (h : d.numOps? = some inst)
    (x y : NDArray d.type) :
    remainderTyped d x y = zipTyped (@NumOps.remainder _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.numOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The code of `remainder?` computes `remainder?`. -/
@[csimp] theorem remainder?_eq_remainder?Impl : @remainder? = @remainder?Impl := by
  funext a b
  unfold remainder? remainder?Impl
  dsimp only
  split
  · rename_i inst h
    exact apply2?_eq_withCast (by simp only [DType.remainderLoop, h]) (remainderTyped_eq h)
  · rename_i h
    unfold apply2? DType.remainderLoop
    rw [h]
    rfl

/-- Whether NumPy rejects `power` with these arguments because of a negative integer exponent: the
result has a signed integer data type and entries, and an entry of `b` is negative. -/
def negativeIntPower (b c : AnyNDArray) : Bool :=
  match b.dtype.toInt? with
  | some f => c.dtype.kind == .int && 0 < c.shape.size && b.arr.toList.any (f · < 0)
  | none => false

/-- NumPy's `power` with promotion and broadcasting (`DType.powLoop`). Fails, as NumPy, if the
result has a signed integer type and an exponent is negative. This is the specification; the code is
`pow?Impl` (`pow?_eq_pow?Impl`). -/
noncomputable def pow? (a b : AnyNDArray) : Except String AnyNDArray :=
  match apply2? DType.powLoop a b with
  | .ok c =>
    if negativeIntPower b c then .error "Integers to negative integer powers are not allowed."
    else .ok c
  | .error e => .error e

theorem powTyped_eq {d : DType} {f : d.type → d.type → d.type} (h : d.pow? = some f)
    (x y : NDArray d.type) : powTyped d x y = zipTyped f (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp [DType.pow?, DType.numOps?] at h <;> subst h <;> rfl

/-- `negativeIntPower` with the test of `anyNegative`. -/
theorem negativeIntPower_eq_anyNegative (b c : AnyNDArray) :
    negativeIntPower b c = (c.dtype.kind == .int && 0 < c.shape.size && anyNegative b) := by
  rw [anyNegative_eq]
  unfold negativeIntPower
  split <;> rename_i h <;> rw [h]
  simp

/-- The code of `pow?` computes `pow?`. -/
@[csimp] theorem pow?_eq_pow?Impl : @pow? = @pow?Impl := by
  funext a b
  unfold pow? pow?Impl
  dsimp only
  cases h : (DType.noBoolResultType a.dtype b.dtype).pow? with
  | some f =>
    rw [apply2?_eq_withCast (by simp only [DType.powLoop, h]) (powTyped_eq h)]
    dsimp only
    cases withCast (DType.noBoolResultType a.dtype b.dtype) a b
      (powTyped (DType.noBoolResultType a.dtype b.dtype)) <;>
      simp only [negativeIntPower_eq_anyNegative]
  | none =>
    have e : apply2? DType.powLoop a b = noLoopError "power" a.dtype b.dtype := by
      unfold apply2? DType.powLoop
      rw [h]
      rfl
    rw [e]
    rfl

/-- NumPy's `maximum` with promotion and broadcasting (`DType.extremumLoop`). This is the
specification; the code is `maximum?Impl` (`maximum?_eq_maximum?Impl`). -/
noncomputable def maximum? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.extremumLoop true) a b

theorem maximumTyped_eq (d : DType) (x y : NDArray d.type) :
    maximumTyped d x y = zipTyped (d.extremum true) (fun c => ⟨d, c⟩) x y := by
  cases d <;> rfl

/-- The code of `maximum?` computes `maximum?`. -/
@[csimp] theorem maximum?_eq_maximum?Impl : @maximum? = @maximum?Impl := by
  funext a b
  exact apply2?_eq_withCast rfl (maximumTyped_eq _)

/-- NumPy's `minimum` with promotion and broadcasting (`DType.extremumLoop`). This is the
specification; the code is `minimum?Impl` (`minimum?_eq_minimum?Impl`). -/
noncomputable def minimum? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.extremumLoop false) a b

theorem minimumTyped_eq (d : DType) (x y : NDArray d.type) :
    minimumTyped d x y = zipTyped (d.extremum false) (fun c => ⟨d, c⟩) x y := by
  cases d <;> rfl

/-- The code of `minimum?` computes `minimum?`. -/
@[csimp] theorem minimum?_eq_minimum?Impl : @minimum? = @minimum?Impl := by
  funext a b
  exact apply2?_eq_withCast rfl (minimumTyped_eq _)

/-- NumPy's `arctan2` with promotion and broadcasting (`DType.floatLoop`). This is the
specification; the code is `atan2?Impl` (`atan2?_eq_atan2?Impl`). -/
noncomputable def atan2? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "arctan2" FloatOps.atan2) a b

/-- The code of `atan2?` computes `atan2?`. -/
theorem atan2Typed_eq {d : DType} {inst : FloatOps d.type} (h : d.floatOps? = some inst)
    (x y : NDArray d.type) :
    atan2Typed d x y = zipTyped (@FloatOps.atan2 _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.floatOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem atan2?_eq_atan2?Impl : @atan2? = @atan2?Impl := by
  funext a b
  unfold atan2? atan2?Impl
  split
  · rename_i d hd
    split
    · rename_i inst h
      exact apply2?_eq_withCast (by simp only [DType.floatLoop, hd, h]) (atan2Typed_eq h)
    · rename_i h
      unfold apply2? DType.floatLoop
      rw [hd]
      simp only [h]
      rfl
  · rename_i e hd
    unfold apply2? DType.floatLoop
    rw [hd]

/-- NumPy's `hypot` with promotion and broadcasting (`DType.floatLoop`). This is the specification;
the code is `hypot?Impl` (`hypot?_eq_hypot?Impl`). -/
noncomputable def hypot? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "hypot" FloatOps.hypot) a b

/-- The code of `hypot?` computes `hypot?`. -/
theorem hypotTyped_eq {d : DType} {inst : FloatOps d.type} (h : d.floatOps? = some inst)
    (x y : NDArray d.type) :
    hypotTyped d x y = zipTyped (@FloatOps.hypot _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.floatOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem hypot?_eq_hypot?Impl : @hypot? = @hypot?Impl := by
  funext a b
  unfold hypot? hypot?Impl
  split
  · rename_i d hd
    split
    · rename_i inst h
      exact apply2?_eq_withCast (by simp only [DType.floatLoop, hd, h]) (hypotTyped_eq h)
    · rename_i h
      unfold apply2? DType.floatLoop
      rw [hd]
      simp only [h]
      rfl
  · rename_i e hd
    unfold apply2? DType.floatLoop
    rw [hd]

/-- NumPy's `copysign` with promotion and broadcasting (`DType.floatLoop`). This is the
specification; the code is `copysign?Impl` (`copysign?_eq_copysign?Impl`). -/
noncomputable def copysign? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "copysign" FloatOps.copysign) a b

/-- The code of `copysign?` computes `copysign?`. -/
theorem copysignTyped_eq {d : DType} {inst : FloatOps d.type} (h : d.floatOps? = some inst)
    (x y : NDArray d.type) :
    copysignTyped d x y = zipTyped (@FloatOps.copysign _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.floatOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem copysign?_eq_copysign?Impl : @copysign? = @copysign?Impl := by
  funext a b
  unfold copysign? copysign?Impl
  split
  · rename_i d hd
    split
    · rename_i inst h
      exact apply2?_eq_withCast (by simp only [DType.floatLoop, hd, h]) (copysignTyped_eq h)
    · rename_i h
      unfold apply2? DType.floatLoop
      rw [hd]
      simp only [h]
      rfl
  · rename_i e hd
    unfold apply2? DType.floatLoop
    rw [hd]

/-- NumPy's `nextafter` with promotion and broadcasting (`DType.floatLoop`). This is the
specification; the code is `nextafter?Impl` (`nextafter?_eq_nextafter?Impl`). -/
noncomputable def nextafter? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "nextafter" FloatOps.nextafter) a b

/-- The code of `nextafter?` computes `nextafter?`. -/
theorem nextafterTyped_eq {d : DType} {inst : FloatOps d.type} (h : d.floatOps? = some inst)
    (x y : NDArray d.type) :
    nextafterTyped d x y = zipTyped (@FloatOps.nextafter _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.floatOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem nextafter?_eq_nextafter?Impl : @nextafter? = @nextafter?Impl := by
  funext a b
  unfold nextafter? nextafter?Impl
  split
  · rename_i d hd
    split
    · rename_i inst h
      exact apply2?_eq_withCast (by simp only [DType.floatLoop, hd, h]) (nextafterTyped_eq h)
    · rename_i h
      unfold apply2? DType.floatLoop
      rw [hd]
      simp only [h]
      rfl
  · rename_i e hd
    unfold apply2? DType.floatLoop
    rw [hd]

/-- NumPy's `logaddexp` with promotion and broadcasting (`DType.floatLoop`). This is the
specification; the code is `logaddexp?Impl` (`logaddexp?_eq_logaddexp?Impl`). -/
noncomputable def logaddexp? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "logaddexp" FloatOps.logaddexp) a b

/-- The code of `logaddexp?` computes `logaddexp?`. -/
theorem logaddexpTyped_eq {d : DType} {inst : FloatOps d.type} (h : d.floatOps? = some inst)
    (x y : NDArray d.type) :
    logaddexpTyped d x y = zipTyped (@FloatOps.logaddexp _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.floatOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem logaddexp?_eq_logaddexp?Impl : @logaddexp? = @logaddexp?Impl := by
  funext a b
  unfold logaddexp? logaddexp?Impl
  split
  · rename_i d hd
    split
    · rename_i inst h
      exact apply2?_eq_withCast (by simp only [DType.floatLoop, hd, h]) (logaddexpTyped_eq h)
    · rename_i h
      unfold apply2? DType.floatLoop
      rw [hd]
      simp only [h]
      rfl
  · rename_i e hd
    unfold apply2? DType.floatLoop
    rw [hd]

/-- NumPy's comparison `op` with promotion and broadcasting (`DType.compareLoop`): a boolean
array. This is the specification; the code is `compare?Impl` (`compare?_eq_compare?Impl`). -/
noncomputable def compare? (op : DType.Comparison) (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.compareLoop op) a b

theorem compareTyped_eq {d : DType}
    (hd : d = .int64 ∨ d = .uint64 ∨ d = .float32 ∨ d = .float64 ∨ d = .complex64 ∨
      d = .complex128)
    (op : DType.Comparison) (x y : NDArray d.type) :
    compareTyped op d x y = zipTyped (d.compare op) (fun c => ⟨.bool, c⟩) x y := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> cases op <;> rfl

/-- The code of `compare?` computes `compare?`. -/
@[csimp] theorem compare?_eq_compare?Impl : @compare? = @compare?Impl := by
  funext op a b
  unfold compare? compare?Impl
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.1 (DType.isSome_toInt?_of_fitsInt64 h.1)
    obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.1 (DType.isSome_toInt?_of_fitsInt64 h.2)
    obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.1
      (DType.isSome_cast?_int64_of_fitsInt64 h.1)
    obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.1
      (DType.isSome_cast?_int64_of_fitsInt64 h.2)
    rw [withCast_eq, hca, hcb]
    dsimp only
    rw [compareTyped_eq (Or.inl rfl), zipTyped_map]
    unfold apply2?
    rw [DType.compareLoop_of_toInt? hfa hfb]
    have hf : (fun x y => DType.compare op .int64 (ca x) (cb y)) =
        fun x y => op.eval (fa x) (fb y) := by
      funext x y
      rw [show DType.compare op .int64 = op.eval from rfl, DType.Comparison.eval_int64,
        DType.toInt_cast_int64 h.1 hca hfa, DType.toInt_cast_int64 h.2 hcb hfb]
    rw [hf]
    dsimp only
    split <;> rename_i hz <;> rw [hz] <;> rfl
  · rename_i h64
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.1 (DType.isSome_toInt?_of_fitsUInt64 h.1)
      obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.1 (DType.isSome_toInt?_of_fitsUInt64 h.2)
      obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.1
        (DType.isSome_cast?_uint64_of_fitsUInt64 h.1)
      obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.1
        (DType.isSome_cast?_uint64_of_fitsUInt64 h.2)
      rw [withCast_eq, hca, hcb]
      dsimp only
      rw [compareTyped_eq (Or.inr (Or.inl rfl)), zipTyped_map]
      unfold apply2?
      rw [DType.compareLoop_of_toInt? hfa hfb]
      have hf : (fun x y => DType.compare op .uint64 (ca x) (cb y)) =
          fun x y => op.eval (fa x) (fb y) := by
        funext x y
        rw [show DType.compare op .uint64 = op.eval from rfl, DType.Comparison.eval_uint64,
          DType.toNat_cast_uint64 h.1 hca hfa, DType.toNat_cast_uint64 h.2 hcb hfb]
      rw [hf]
      dsimp only
      split <;> rename_i hz <;> rw [hz] <;> rfl
    · split
      · unfold apply2?
        split <;> rename_i hl <;> simp only [hl]
        split <;> rename_i hz <;> simp only [hz]
      · rename_i h
        have hl : DType.compareLoop op a.dtype b.dtype = DType.BinaryLoop.viaCast
            (DType.resultType a.dtype b.dtype) .bool
            ((DType.resultType a.dtype b.dtype).compare op) a.dtype b.dtype := by
          unfold DType.compareLoop
          split
          · rename_i fa fb hfa hfb
            simp [hfa, hfb] at h
          · rfl
        have h' : ¬((a.dtype.toInt?).isSome ∧ (b.dtype.toInt?).isSome) := by
          simpa using h
        exact apply2?_eq_withCast hl (compareTyped_eq (by
          rcases DType.resultType_of_toInt? h' with h | h | h | h <;> simp [h]) op)

/-- NumPy's `equal` with promotion and broadcasting. -/
def equal? (a b : AnyNDArray) : Except String AnyNDArray := compare? .equal a b

/-- NumPy's `not_equal` with promotion and broadcasting. -/
def notEqual? (a b : AnyNDArray) : Except String AnyNDArray := compare? .notEqual a b

/-- NumPy's `less` with promotion and broadcasting. -/
def less? (a b : AnyNDArray) : Except String AnyNDArray := compare? .less a b

/-- NumPy's `less_equal` with promotion and broadcasting. -/
def lessEqual? (a b : AnyNDArray) : Except String AnyNDArray := compare? .lessEqual a b

/-- NumPy's `greater` with promotion and broadcasting. -/
def greater? (a b : AnyNDArray) : Except String AnyNDArray := compare? .greater a b

/-- NumPy's `greater_equal` with promotion and broadcasting. -/
def greaterEqual? (a b : AnyNDArray) : Except String AnyNDArray := compare? .greaterEqual a b

/-- NumPy's `bitwise_and` with promotion and broadcasting (`DType.bitLoop`). This is the
specification; the code is `bitwiseAnd?Impl` (`bitwiseAnd?_eq_bitwiseAnd?Impl`). -/
noncomputable def bitwiseAnd? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.bitLoop "bitwise_and" BitOps.bitwiseAnd) a b

/-- The code of `bitwiseAnd?` computes `bitwiseAnd?`. -/
theorem bitwiseAndTyped_eq {d : DType} {inst : BitOps d.type} (h : d.bitOps? = some inst)
    (x y : NDArray d.type) :
    bitwiseAndTyped d x y = zipTyped (@BitOps.bitwiseAnd _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.bitOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first | rfl | (simp only [bitwiseAndTyped, boolAnd_eq]; rfl) |
      (simp only [bitwiseAndTyped, boolAnd_eq]
       have hf : (BitOps.bitwiseAnd : Bool → Bool → Bool) = fun p q => p && q :=
         funext fun p => funext fun q => by cases p <;> cases q <;> decide
       rw [hf]; rfl)

@[csimp] theorem bitwiseAnd?_eq_bitwiseAnd?Impl : @bitwiseAnd? = @bitwiseAnd?Impl := by
  funext a b
  unfold bitwiseAnd? bitwiseAnd?Impl
  dsimp only
  split
  · rename_i inst h
    exact apply2?_eq_withCast (by simp only [DType.bitLoop, h]) (bitwiseAndTyped_eq h)
  · rename_i h
    unfold apply2? DType.bitLoop
    rw [h]
    rfl

/-- NumPy's `bitwise_or` with promotion and broadcasting (`DType.bitLoop`). This is the
specification; the code is `bitwiseOr?Impl` (`bitwiseOr?_eq_bitwiseOr?Impl`). -/
noncomputable def bitwiseOr? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.bitLoop "bitwise_or" BitOps.bitwiseOr) a b

/-- The code of `bitwiseOr?` computes `bitwiseOr?`. -/
theorem bitwiseOrTyped_eq {d : DType} {inst : BitOps d.type} (h : d.bitOps? = some inst)
    (x y : NDArray d.type) :
    bitwiseOrTyped d x y = zipTyped (@BitOps.bitwiseOr _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.bitOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first | rfl | (simp only [bitwiseOrTyped, boolOr_eq]; rfl) |
      (simp only [bitwiseOrTyped, boolOr_eq]
       have hf : (BitOps.bitwiseOr : Bool → Bool → Bool) = fun p q => p || q :=
         funext fun p => funext fun q => by cases p <;> cases q <;> decide
       rw [hf]; rfl)

@[csimp] theorem bitwiseOr?_eq_bitwiseOr?Impl : @bitwiseOr? = @bitwiseOr?Impl := by
  funext a b
  unfold bitwiseOr? bitwiseOr?Impl
  dsimp only
  split
  · rename_i inst h
    exact apply2?_eq_withCast (by simp only [DType.bitLoop, h]) (bitwiseOrTyped_eq h)
  · rename_i h
    unfold apply2? DType.bitLoop
    rw [h]
    rfl

/-- NumPy's `bitwise_xor` with promotion and broadcasting (`DType.bitLoop`). This is the
specification; the code is `bitwiseXor?Impl` (`bitwiseXor?_eq_bitwiseXor?Impl`). -/
noncomputable def bitwiseXor? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.bitLoop "bitwise_xor" BitOps.bitwiseXor) a b

/-- The code of `bitwiseXor?` computes `bitwiseXor?`. -/
theorem bitwiseXorTyped_eq {d : DType} {inst : BitOps d.type} (h : d.bitOps? = some inst)
    (x y : NDArray d.type) :
    bitwiseXorTyped d x y = zipTyped (@BitOps.bitwiseXor _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.bitOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem bitwiseXor?_eq_bitwiseXor?Impl : @bitwiseXor? = @bitwiseXor?Impl := by
  funext a b
  unfold bitwiseXor? bitwiseXor?Impl
  dsimp only
  split
  · rename_i inst h
    exact apply2?_eq_withCast (by simp only [DType.bitLoop, h]) (bitwiseXorTyped_eq h)
  · rename_i h
    unfold apply2? DType.bitLoop
    rw [h]
    rfl

/-- NumPy's `left_shift` with promotion and broadcasting (`DType.shiftLoop`). This is the
specification; the code is `bitwiseLeftShift?Impl` (`bitwiseLeftShift?_eq_bitwiseLeftShift?Impl`). -/
noncomputable def bitwiseLeftShift? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.shiftLoop "left_shift" ShiftOps.leftShift) a b

/-- The code of `bitwiseLeftShift?` computes `bitwiseLeftShift?`. -/
theorem leftShiftTyped_eq {d : DType} {inst : ShiftOps d.type} (h : d.shiftOps? = some inst)
    (x y : NDArray d.type) :
    leftShiftTyped d x y = zipTyped (@ShiftOps.leftShift _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.shiftOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem bitwiseLeftShift?_eq_bitwiseLeftShift?Impl :
    @bitwiseLeftShift? = @bitwiseLeftShift?Impl := by
  funext a b
  unfold bitwiseLeftShift? bitwiseLeftShift?Impl
  dsimp only
  split
  · rename_i inst h
    exact apply2?_eq_withCast (by simp only [DType.shiftLoop, h]) (leftShiftTyped_eq h)
  · rename_i h
    unfold apply2? DType.shiftLoop
    rw [h]
    rfl

/-- NumPy's `right_shift` with promotion and broadcasting (`DType.shiftLoop`). This is the
specification; the code is `bitwiseRightShift?Impl`
(`bitwiseRightShift?_eq_bitwiseRightShift?Impl`). -/
noncomputable def bitwiseRightShift? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.shiftLoop "right_shift" ShiftOps.rightShift) a b

/-- The code of `bitwiseRightShift?` computes `bitwiseRightShift?`. -/
theorem rightShiftTyped_eq {d : DType} {inst : ShiftOps d.type} (h : d.shiftOps? = some inst)
    (x y : NDArray d.type) :
    rightShiftTyped d x y = zipTyped (@ShiftOps.rightShift _ inst) (fun c => ⟨d, c⟩) x y := by
  cases d <;> simp only [DType.shiftOps?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

@[csimp] theorem bitwiseRightShift?_eq_bitwiseRightShift?Impl :
    @bitwiseRightShift? = @bitwiseRightShift?Impl := by
  funext a b
  unfold bitwiseRightShift? bitwiseRightShift?Impl
  dsimp only
  split
  · rename_i inst h
    exact apply2?_eq_withCast (by simp only [DType.shiftLoop, h]) (rightShiftTyped_eq h)
  · rename_i h
    unfold apply2? DType.shiftLoop
    rw [h]
    rfl

/-- NumPy's `logical_and` on arrays of any data types (`DType.logicalLoop`). This is the
specification; the code is `logicalAnd?Impl` (`logicalAnd?_eq_logicalAnd?Impl`). -/
noncomputable def logicalAnd? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.logicalLoop (· && ·)) a b

/-- The code of `logicalAnd?` computes `logicalAnd?`. -/
@[csimp] theorem logicalAnd?_eq_logicalAnd?Impl : @logicalAnd? = @logicalAnd?Impl := by
  funext a b
  exact apply2?_eq_withCast rfl fun _ _ => by simp only [boolAnd_eq]; rfl

/-- NumPy's `logical_or` on arrays of any data types (`DType.logicalLoop`). This is the
specification; the code is `logicalOr?Impl` (`logicalOr?_eq_logicalOr?Impl`). -/
noncomputable def logicalOr? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.logicalLoop (· || ·)) a b

/-- The code of `logicalOr?` computes `logicalOr?`. -/
@[csimp] theorem logicalOr?_eq_logicalOr?Impl : @logicalOr? = @logicalOr?Impl := by
  funext a b
  exact apply2?_eq_withCast rfl fun _ _ => by simp only [boolOr_eq]; rfl

/-- NumPy's `logical_xor` on arrays of any data types (`DType.logicalLoop`). This is the
specification; the code is `logicalXor?Impl` (`logicalXor?_eq_logicalXor?Impl`). -/
noncomputable def logicalXor? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.logicalLoop xor) a b

/-- The code of `logicalXor?` computes `logicalXor?`. -/
@[csimp] theorem logicalXor?_eq_logicalXor?Impl : @logicalXor? = @logicalXor?Impl := by
  funext a b
  exact apply2?_eq_withCast rfl fun _ _ => rfl

/-- `floorDivide?`, panicking on failure. -/
def floorDivide! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.floorDivide? b)
/-- `remainder?`, panicking on failure. -/
def remainder! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.remainder? b)
/-- `pow?`, panicking on failure. -/
def pow! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.pow? b)
/-- `maximum?`, panicking on failure. -/
def maximum! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.maximum? b)
/-- `minimum?`, panicking on failure. -/
def minimum! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.minimum? b)
/-- `atan2?`, panicking on failure. -/
def atan2! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.atan2? b)
/-- `hypot?`, panicking on failure. -/
def hypot! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.hypot? b)
/-- `copysign?`, panicking on failure. -/
def copysign! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.copysign? b)
/-- `nextafter?`, panicking on failure. -/
def nextafter! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.nextafter? b)
/-- `logaddexp?`, panicking on failure. -/
def logaddexp! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logaddexp? b)
/-- `equal?`, panicking on failure. -/
def equal! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.equal? b)
/-- `notEqual?`, panicking on failure. -/
def notEqual! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.notEqual? b)
/-- `less?`, panicking on failure. -/
def less! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.less? b)
/-- `lessEqual?`, panicking on failure. -/
def lessEqual! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.lessEqual? b)
/-- `greater?`, panicking on failure. -/
def greater! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.greater? b)
/-- `greaterEqual?`, panicking on failure. -/
def greaterEqual! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.greaterEqual? b)
/-- `bitwiseAnd?`, panicking on failure. -/
def bitwiseAnd! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseAnd? b)
/-- `bitwiseOr?`, panicking on failure. -/
def bitwiseOr! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseOr? b)
/-- `bitwiseXor?`, panicking on failure. -/
def bitwiseXor! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseXor? b)
/-- `bitwiseLeftShift?`, panicking on failure. -/
def bitwiseLeftShift! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseLeftShift? b)
/-- `bitwiseRightShift?`, panicking on failure. -/
def bitwiseRightShift! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseRightShift? b)
/-- `logicalAnd?`, panicking on failure. -/
def logicalAnd! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logicalAnd? b)
/-- `logicalOr?`, panicking on failure. -/
def logicalOr! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logicalOr? b)
/-- `logicalXor?`, panicking on failure. -/
def logicalXor! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logicalXor? b)

end AnyNDArray

end Numeric
