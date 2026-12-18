/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyReduce
public import Numeric.NDArray.Compare
public import Numeric.NDArray.Statistics
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Statistics

/-!
# Statistics that ignore NaNs, and `ptp`

* `nanmax?` and `nanmin?` fold each fiber with NumPy's `fmax` and `fmin` (`fmaxEntry`,
  `fminEntry`), which ignore a NaN unless both arguments are NaN: a fiber of NaNs gives NaN.
* `nanargmax?` and `nanargmin?` are `argmax?` and `argmin?` of the array whose NaNs are replaced by
  `-∞` (`+∞`); they fail if a fiber has only NaNs, as in NumPy.
* `AnyNDArray.nansum?`, `nanprod?`, `nancumsum?` and `nancumprod?` replace the NaNs by `0` (`1`) —
  for complex numbers, the entries with a NaN part — and then are `sum?`, `prod?`,
  `cumulativeSum?` and `cumulativeProd?` (without an axis, the cumulative ones flatten the array, as
  NumPy's `nancumsum`).
* `nanmean?` is NumPy's `nanmean`: the sum of the non-NaN entries of each fiber divided by their
  number (`NanMeanOps`: for `float32` entries, the quotient is computed in `float64` and rounded to
  `float32`, as NumPy does; integers are converted to `float64`). NaN for a fiber without such
  entries.
* `ptp?` is NumPy's `ptp`: `max - min` along the axes, in the type of the entries (wrapping around
  for integers).
-/

public section

universe u

namespace Numeric

/-- NumPy's `fmax`: `a` if `a ≥ b` or `b` is NaN, otherwise `b`. -/
@[expose] def fmaxEntry {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α) : α :=
  if decide (b ≤ a) || HasNaN.isNaN b then a else b

/-- NumPy's `fmin`: `a` if `a ≤ b` or `b` is NaN, otherwise `b`. -/
@[expose] def fminEntry {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α) : α :=
  if decide (a ≤ b) || HasNaN.isNaN b then a else b

/-- The replacement of NaN entries by a value given as a `float64`; the identity on types without
NaN. -/
class NanTo (α : Type) where
  nanTo : Float → α → α

instance : NanTo Float := ⟨fun v x => if x.isNaN then v else x⟩
instance : NanTo Float32 := ⟨fun v x => if x.isNaN then v.toFloat32 else x⟩
instance : NanTo Bool := ⟨fun _ x => x⟩
instance : NanTo Int8 := ⟨fun _ x => x⟩
instance : NanTo Int16 := ⟨fun _ x => x⟩
instance : NanTo Int32 := ⟨fun _ x => x⟩
instance : NanTo Int64 := ⟨fun _ x => x⟩
instance : NanTo UInt8 := ⟨fun _ x => x⟩
instance : NanTo UInt16 := ⟨fun _ x => x⟩
instance : NanTo UInt32 := ⟨fun _ x => x⟩
instance : NanTo UInt64 := ⟨fun _ x => x⟩

/-- NumPy's `nanmean` of a list of entries of type `α`, with a result of type `β`: the sum of the
non-NaN entries, from `0` and in order, divided by their number. -/
class NanMeanOps (α : Type) (β : outParam Type) where
  meanOf : List α → β

instance : NanMeanOps Float Float where
  meanOf xs := xs.foldl (fun acc (x : Float) => if x.isNaN then acc else acc + x) 0 /
    Float.ofNat (xs.countP fun (x : Float) => !x.isNaN)

/-- On `float32`, the sum is in `float32` and the quotient in `float64`, rounded to `float32`. -/
instance : NanMeanOps Float32 Float32 where
  meanOf xs := ((xs.foldl (fun acc (x : Float32) => if x.isNaN then acc else acc + x) 0).toFloat /
    Float.ofNat (xs.countP fun (x : Float32) => !x.isNaN)).toFloat32

/-- On integers and booleans, `nanmean` is NumPy's `mean`, in `float64`. -/
@[expose, reducible] def NanMeanOps.ofCast (α : Type) [AsType α Float] : NanMeanOps α Float where
  meanOf xs := xs.foldl (fun acc x => acc + (AsType.cast x : Float)) 0 / Float.ofNat xs.length

instance : NanMeanOps Bool Float := .ofCast Bool
instance : NanMeanOps Int8 Float := .ofCast Int8
instance : NanMeanOps Int16 Float := .ofCast Int16
instance : NanMeanOps Int32 Float := .ofCast Int32
instance : NanMeanOps Int64 Float := .ofCast Int64
instance : NanMeanOps UInt8 Float := .ofCast UInt8
instance : NanMeanOps UInt16 Float := .ofCast UInt16
instance : NanMeanOps UInt32 Float := .ofCast UInt32
instance : NanMeanOps UInt64 Float := .ofCast UInt64

namespace NDArray

variable {α : Type} [Storage α]

/-- NumPy's `nanmax(a, axis, keepdims)`: `fmax` over each fiber. `none` where NumPy raises: invalid
axes or empty fibers. -/
@[expose, specialize] def nanmax? [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? fmaxEntry default axis keepdims

/-- NumPy's `nanmin(a, axis, keepdims)`: `fmin` over each fiber. -/
@[expose, specialize] def nanmin? [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? fminEntry default axis keepdims

/-- Whether some fiber along `axis` (all the entries if `none`) has only NaNs. A 0-dimensional
array is its only fiber, whatever the axis, as for NumPy's reductions. -/
@[expose] def hasAllNaNFiber [HasNaN α] (a : NDArray α) (axis : Option Int) : Bool :=
  if a.ndim = 0 then a.toList.all HasNaN.isNaN
  else
    match a.reduceNonempty? (fun f => f.toList.all HasNaN.isNaN) (axis.map ([·])) false with
    | some r => r.toList.any id
    | none => false

/-- NumPy's `nanargmax(a, axis, keepdims)`: `argmax?` with the NaNs replaced by `-∞`. `none` where
NumPy raises: a fiber of NaNs, an invalid axis, or empty fibers. -/
@[expose, specialize] def nanargmax? [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int := none) (keepdims : Bool := false) : Option (NDArray Nat) :=
  if a.hasAllNaNFiber axis then none
  else (a.map (NanTo.nanTo (-(1 / 0)))).argmax? axis keepdims

/-- NumPy's `nanargmin(a, axis, keepdims)`: `argmin?` with the NaNs replaced by `+∞`. -/
@[expose, specialize] def nanargmin? [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int := none) (keepdims : Bool := false) : Option (NDArray Nat) :=
  if a.hasAllNaNFiber axis then none
  else (a.map (NanTo.nanTo (1 / 0))).argmin? axis keepdims

/-- NumPy's `nanmean(a, axis, keepdims)`. `none` if an axis is out of range or repeated. -/
@[expose] def nanmean? {β : Type} [Storage β] [NanMeanOps α β] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m => some (a.reduce (fun f => NanMeanOps.meanOf f.toList) m (length_axisMask h) keepdims)

/-- NumPy's `ptp(a, axis, keepdims)`: the maximum minus the minimum of each fiber. -/
@[expose] def ptp? [LT α] [DecidableLT α] [BEq α] [Inhabited α] [Sub α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) := do
  let mx ← a.max? axis keepdims
  let mn ← a.min? axis keepdims
  zipWith? (· - ·) mx mn

end NDArray

namespace AnyNDArray

/-- The array with its NaNs replaced by `v` (for complex numbers: the entries with a NaN part,
replaced by `v + 0i`). Each branch views the array at the Lean type of its data type, so that its
`map` compiles for that type. -/
def replaceNaN (a : AnyNDArray) (v : Float) : AnyNDArray :=
  match a with
  | ⟨.float64, x⟩ =>
    let x : NDArray Float := x
    HasDType.toAny (x.map (NanTo.nanTo v))
  | ⟨.float32, x⟩ =>
    let x : NDArray Float32 := x
    HasDType.toAny (x.map (NanTo.nanTo v))
  | ⟨.complex128, x⟩ =>
    let x : NDArray Complex128 := x
    HasDType.toAny (x.map fun z => if z.re.isNaN || z.im.isNaN then ⟨v, 0⟩ else z)
  | ⟨.complex64, x⟩ =>
    let x : NDArray Complex64 := x
    HasDType.toAny (x.map fun z => if z.re.isNaN || z.im.isNaN then ⟨v.toFloat32, 0⟩ else z)
  | a => a

/-- The array flattened. -/
def flatten (a : AnyNDArray) : AnyNDArray := ⟨a.dtype, a.arr.flatten⟩

/-- NumPy's `nansum(a, axis, dtype, keepdims)`. -/
def nansum? (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false)
    (dtype : Option DType := none) : Except String AnyNDArray :=
  (a.replaceNaN 0).sum? axis keepdims dtype

/-- NumPy's `nanprod(a, axis, dtype, keepdims)`. -/
def nanprod? (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false)
    (dtype : Option DType := none) : Except String AnyNDArray :=
  (a.replaceNaN 1).prod? axis keepdims dtype

/-- NumPy's `nancumsum(a, axis, dtype)`: without an axis, of the flattened array. -/
def nancumsum? (a : AnyNDArray) (axis : Option Int := none) (dtype : Option DType := none) :
    Except String AnyNDArray :=
  match axis with
  | none => (a.replaceNaN 0).flatten.cumulativeSum? (some 0) false dtype
  | some _ => (a.replaceNaN 0).cumulativeSum? axis false dtype

/-- NumPy's `nancumprod(a, axis, dtype)`: without an axis, of the flattened array. -/
def nancumprod? (a : AnyNDArray) (axis : Option Int := none) (dtype : Option DType := none) :
    Except String AnyNDArray :=
  match axis with
  | none => (a.replaceNaN 1).flatten.cumulativeProd? (some 0) false dtype
  | some _ => (a.replaceNaN 1).cumulativeProd? axis false dtype

end AnyNDArray

end Numeric
