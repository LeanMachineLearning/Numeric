/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Fiber.Defs
public import Numeric.NDArray.Fiber.Impl
public import Numeric.Properties.Storage.Reduce
public import Numeric.Properties.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Fiber.Impl
import all Numeric.NDArray.Manipulation

/-!
# Fibers of reductions

The reduced axes of a reduction are given by a mask: a list of booleans with one entry per axis,
`true` for the reduced axes (`Numeric.NDArray.Fiber.Defs`). For an output multi-index `j`, the
*fiber* of `j` is the array of the entries of `a` whose kept coordinates are `j`, indexed by their
reduced coordinates (`NDArray.fiber`). The reductions of `Numeric.NDArray.Reduce` are specified by
their fibers. `fiber` is a specification, a gather; its code `fiberImpl`
(`Numeric.NDArray.Fiber.Impl`) reads the entries at affine positions of the buffer of `a`
(`fiber_eq_fiberImpl`).

When the reduced axes are consecutive (`blockMask`), the kernel `NDArray.reduceBlockWith` of
`Numeric.NDArray.Fiber.Impl` reduces the fibers reading the buffer of `a` in order, without building
them. Their properties are in `Numeric.Properties.NDArray.Fiber`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- The fiber of `a` over the kept coordinates `j`: the entries of `a` whose kept coordinates are
`j`, indexed by their reduced coordinates, so that the entry at `k` is the entry of `a` at
`interleave m j k`. This is the specification; the code is `fiberImpl` (`fiber_eq_fiberImpl`). -/
@[expose] noncomputable def fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) : NDArray α :=
  a.gather (reducedShape m a.shape) (interleave m j) fun _ hk => inBounds_interleave hm hj hk

/-- The code of `fiber` computes `fiber`. -/
@[csimp] theorem fiber_eq_fiberImpl : @fiber = @fiberImpl := by
  funext α _ a m hm j hj
  apply NDArray.ext (by
    simp only [fiber, fiberImpl, gather, shape_ofFn]; exact (shape_gatherCert ..).symm)
  intro k _ _
  simp only [fiber, fiberImpl, gather, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

end NDArray

end Numeric
