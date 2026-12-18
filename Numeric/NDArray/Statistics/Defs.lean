/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Fiber.Defs
public import Numeric.Pairwise
public import Numeric.Scalar.Ops

/-!
# Definitions of the statistical functions

The definitions that the specifications of `Numeric.NDArray.Statistics` and their code in
`Numeric.NDArray.Statistics.Impl` share: the mask of the axis argument of `argmax` and `argmin`
(`argAxisMask`), and the mean and the variance of the entries of an array in NumPy's order
(`meanAll`, `varAll`).
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- The mask of the axis argument of `argmax` and `argmin`: `none` reduces all axes. As in NumPy, a
0-dimensional array counts as a 1-dimensional one for the axis, which can then be `0` or `-1`. -/
@[expose] def argAxisMask (ndim : Nat) (axis : Option Int) : Option (List Bool) :=
  match axis with
  | none => axisMask ndim none
  | some k => if ndim = 0 ∧ (k = 0 ∨ k = -1) then axisMask 0 none else axisMask ndim (some [k])

theorem length_argAxisMask {ndim : Nat} {axis : Option Int} {m : List Bool}
    (h : argAxisMask ndim axis = some m) : m.length = ndim := by
  unfold argAxisMask at h
  split at h
  · exact length_axisMask h
  · split at h
    · rename_i hk
      rw [hk.1]
      exact length_axisMask h
    · exact length_axisMask h

section Mean

variable [FloatOps α] [Add α] [Div α] [Zero α] [PairwiseSumOps α]

/-- The mean of the entries of `a`, a fiber of a reduction whose runs have `L` entries
(`runLength`), as NumPy computes it: their sum in NumPy's order (`sumRuns L L`), divided by their
number. NaN if there are none (`0 / 0`). -/
@[expose] def meanAll (L : Nat) (a : NDArray α) : α :=
  sumRuns L L a.toList / FloatOps.ofNat a.size

end Mean

section Var

variable [FloatOps α] [Add α] [Sub α] [Mul α] [Div α] [Zero α] [PairwiseSumOps α] [LT α]
  [DecidableLT α] [BEq α]

/-- The variance of the entries of `a`, a fiber of a reduction whose runs have `L` entries
(`runLength`), with the correction `c`, as NumPy computes it: the squares `(x - μ) * (x - μ)` of the
deviations from the mean `μ = meanAll L a`, summed in NumPy's order (`sumRuns L L`), divided by
`max (n - c) 0`, where `n` is the number of entries. -/
@[expose] def varAll (L : Nat) (a : NDArray α) (c : α) : α :=
  let μ := a.meanAll L
  sumRuns L L (a.toList.map fun x => (x - μ) * (x - μ)) /
    Scalar.maximum (FloatOps.ofNat a.size - c) 0

end Var

end NDArray

end Numeric
