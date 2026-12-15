/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Index
import all Numeric.NDArray.Index
public import Numeric.Spec.NDArray.Manipulation
public import Numeric.Spec.NDArray.Affine
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Index`

The theorems about the definitions of `Numeric.NDArray.Index`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Index`.
-/

public section


universe u

namespace Numeric

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    (a.index ops h).shape = AxisSel.outShape ops := by
  simp [index]

@[simp] theorem getElem_index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (j : List Nat) (hj : InBounds j (a.index ops h).shape) :
    (a.index ops h)[j] = a[AxisSel.source ops j]'(AxisSel.inBounds_source h (by simpa using hj)) :=
  getElem_gatherCert ..

end NDArray

end Numeric
