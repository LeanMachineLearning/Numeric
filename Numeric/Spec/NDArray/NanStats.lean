/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.NanStats
public import Numeric.Spec.NDArray.Statistics
import all Numeric.NDArray.NanStats

/-!
# Properties of `Numeric.NDArray.NanStats`

The functions of `Numeric.NDArray.NanStats` are the reductions of `Numeric.NDArray.Statistics` and
`Numeric.AnyReduce` with NaN-ignoring folds or after replacing the NaNs, which these theorems state;
the theorems of those files then describe their entries.
-/

public section

namespace Numeric

theorem fmaxEntry_of_isNaN {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α)
    (h : HasNaN.isNaN b = true) : fmaxEntry a b = a := by
  simp [fmaxEntry, h]

theorem fminEntry_of_isNaN {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α)
    (h : HasNaN.isNaN b = true) : fminEntry a b = a := by
  simp [fminEntry, h]

/-- On a type without NaNs that is totally preordered, `fmax` is the maximum (the first argument on
ties). -/
theorem fmaxEntry_of_not_isNaN {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α)
    (h : HasNaN.isNaN b = false) : fmaxEntry a b = if b ≤ a then a else b := by
  simp [fmaxEntry, h]

namespace NDArray

variable {α : Type} [Storage α]

theorem nanmax?_eq [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.nanmax? axis keepdims = a.reduceFoldFirstNonempty? fmaxEntry default axis keepdims := by
  rfl

theorem nanmin?_eq [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.nanmin? axis keepdims = a.reduceFoldFirstNonempty? fminEntry default axis keepdims := by
  rfl

/-- `nanargmax?` fails on a fiber of NaNs. -/
theorem nanargmax?_eq_none [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = true) :
    a.nanargmax? axis keepdims = none := by
  simp [nanargmax?, h]

/-- Without a fiber of NaNs, `nanargmax?` is `argmax?` with the NaNs replaced by `-∞`. -/
theorem nanargmax?_eq [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = false) :
    a.nanargmax? axis keepdims = (a.map (NanTo.nanTo (-(1 / 0)))).argmax? axis keepdims := by
  simp [nanargmax?, h]

theorem nanargmin?_eq_none [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = true) :
    a.nanargmin? axis keepdims = none := by
  simp [nanargmin?, h]

theorem nanargmin?_eq [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = false) :
    a.nanargmin? axis keepdims = (a.map (NanTo.nanTo (1 / 0))).argmin? axis keepdims := by
  simp [nanargmin?, h]


theorem nanmean?_eq {β : Type} [Storage β] [NanMeanOps α β] (a : NDArray α)
    {axis : Option (List Int)} {keepdims : Bool} {m : List Bool} (h : axisMask a.ndim axis = some m) :
    a.nanmean? axis keepdims = some (a.reduce (fun f => NanMeanOps.meanOf f.toList) m
      (length_axisMask h) keepdims) := by
  unfold nanmean?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl

/-- `ptp` is the maximum minus the minimum. -/
theorem ptp?_eq [LT α] [DecidableLT α] [BEq α] [Inhabited α] [Sub α] (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.ptp? axis keepdims = (a.max? axis keepdims).bind fun mx =>
      (a.min? axis keepdims).bind fun mn => zipWith? (· - ·) mx mn := by
  rfl

end NDArray

namespace AnyNDArray

theorem nansum?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) : a.nansum? axis keepdims dtype = (a.replaceNaN 0).sum? axis keepdims dtype :=
  by rfl

theorem nanprod?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) :
    a.nanprod? axis keepdims dtype = (a.replaceNaN 1).prod? axis keepdims dtype := by
  rfl

theorem nancumsum?_none (a : AnyNDArray) (dtype : Option DType) :
    a.nancumsum? none dtype = (a.replaceNaN 0).flatten.cumulativeSum? (some 0) false dtype := by
  rfl

theorem nancumsum?_some (a : AnyNDArray) (k : Int) (dtype : Option DType) :
    a.nancumsum? (some k) dtype = (a.replaceNaN 0).cumulativeSum? (some k) false dtype := by
  rfl

/-- Arrays of integers and booleans have no NaN to replace. -/
theorem replaceNaN_of_not_inexact (a : AnyNDArray) (v : Float)
    (h : a.dtype ≠ .float32 ∧ a.dtype ≠ .float64 ∧ a.dtype ≠ .complex64 ∧ a.dtype ≠ .complex128) :
    a.replaceNaN v = a := by
  obtain ⟨dt, x⟩ := a
  cases dt <;> simp_all [replaceNaN]

end AnyNDArray

end Numeric
