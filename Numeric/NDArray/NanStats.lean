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

namespace NDArray

variable {α : Type} [Storage α]

/-- NumPy's `nanmax(a, axis, keepdims)`: `fmax` over each fiber. `none` where NumPy raises: invalid
axes or empty fibers. -/
@[specialize] def nanmax? [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? fmaxEntry default axis keepdims

/-- NumPy's `nanmin(a, axis, keepdims)`: `fmin` over each fiber. -/
@[specialize] def nanmin? [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? fminEntry default axis keepdims

/-- Whether some fiber along `axis` (all the entries if `none`) has only NaNs. -/
def hasAllNaNFiber [HasNaN α] (a : NDArray α) (axis : Option Int) : Bool :=
  match a.reduceNonempty? (fun f => f.toList.all HasNaN.isNaN) (axis.map ([·])) false with
  | some r => r.toList.any id
  | none => false

/-- NumPy's `nanargmax(a, axis, keepdims)`: `argmax?` with the NaNs replaced by `-∞`. `none` where
NumPy raises: a fiber of NaNs, an invalid axis, or empty fibers. -/
@[specialize] def nanargmax? [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int := none) (keepdims : Bool := false) : Option (NDArray Nat) :=
  if a.hasAllNaNFiber axis then none
  else (a.map (NanTo.nanTo (-(1 / 0)))).argmax? axis keepdims

/-- NumPy's `nanargmin(a, axis, keepdims)`: `argmin?` with the NaNs replaced by `+∞`. -/
@[specialize] def nanargmin? [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int := none) (keepdims : Bool := false) : Option (NDArray Nat) :=
  if a.hasAllNaNFiber axis then none
  else (a.map (NanTo.nanTo (1 / 0))).argmin? axis keepdims

/-- NumPy's `ptp(a, axis, keepdims)`: the maximum minus the minimum of each fiber. -/
def ptp? [LT α] [DecidableLT α] [BEq α] [Inhabited α] [Sub α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) := do
  let mx ← a.max? axis keepdims
  let mn ← a.min? axis keepdims
  zipWith? (· - ·) mx mn

end NDArray

namespace AnyNDArray

/-- The array with its NaNs replaced by `v` (for complex numbers: the entries with a NaN part,
replaced by `v + 0i`). -/
def replaceNaN (a : AnyNDArray) (v : Float) : AnyNDArray :=
  match a with
  | ⟨.float64, x⟩ => ⟨.float64, x.map (NanTo.nanTo v)⟩
  | ⟨.float32, x⟩ => ⟨.float32, x.map (NanTo.nanTo v)⟩
  | ⟨.complex128, x⟩ =>
    ⟨.complex128, x.map fun z => if z.re.isNaN || z.im.isNaN then ⟨v, 0⟩ else z⟩
  | ⟨.complex64, x⟩ =>
    ⟨.complex64, x.map fun z => if z.re.isNaN || z.im.isNaN then ⟨v.toFloat32, 0⟩ else z⟩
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
