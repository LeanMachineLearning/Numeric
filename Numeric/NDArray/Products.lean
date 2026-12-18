/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Products.Defs
public import Numeric.NDArray.Products.Impl
public import Numeric.Properties.NDArray.Products.Impl
public import Numeric.NDArray.Linalg
public import Numeric.NDArray.Contraction
public import Numeric.NDArray.Dims

/-!
# `dot`, `inner`, `vdot` and `kron`

* `dot?` is NumPy's `dot(a, b)`: the product with a 0-dimensional array; otherwise the sum over the
  last axis of `a` and the second-to-last axis of `b` (the only axis if `b` is 1-dimensional), by
  `tensordotAxes?`.
* `inner?` is NumPy's `inner(a, b)`: the sum over the last axes of `a` and `b`.
* `vdot?` is NumPy's `vdot(a, b)`: the sum of the products of the conjugates of the entries of the
  flattened `a` with the entries of the flattened `b` (`vdotCore?` without the conjugation).
* `kron` is NumPy's `kron(a, b)`: with the shapes padded on the left by `1`s to the same number of
  axes, the entry at `(i_k * n_k + j_k)_k` is `a[i] * b[j]` (`n` the shape of `b`). This is its
  specification; its code `kronImpl` (`Numeric.NDArray.Products.Impl`, `kron_eq_kronImpl`) is the
  broadcast product of `a` and `b` reshaped with interleaved axes, reshaped to the products of the
  shapes.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `dot(a, b)`. `none` where NumPy raises: the summed axes have different lengths. -/
@[expose] def dot? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
  else if b.ndim = 1 then tensordotAxes? a b [-1] [0]
  else tensordotAxes? a b [-1] [-2]

/-- NumPy's `inner(a, b)`. `none` where NumPy raises: the last axes have different lengths. -/
@[expose] def inner? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
  else tensordotAxes? a b [-1] [-1]

/-- `vdot` without the conjugation: the sum of the products of the entries of `a` and `b` in
row-major order. `none` if the arrays have different sizes. -/
@[expose] def vdotCore? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.shape.size = b.shape.size then tensordotAxes? a.ravel b.ravel [0] [0] else none

/-- NumPy's `vdot(a, b)`: the sum of the products of the conjugates of the entries of `a` with the
entries of `b`, in row-major order. `none` if the arrays have different sizes. On real entries the
conjugation does nothing. -/
@[expose] def vdot? [Add α] [Mul α] [Zero α] [Conjugate α] (a b : NDArray α) : Option (NDArray α) :=
  vdotCore? a.conjugate b

/-- NumPy's `kron(a, b)`: with the shapes of `a` and `b` padded on the left by `1`s to the same
number of axes, and `t` the padded shape of `b`, the entry at `j` is `a[j / t] * b[j % t]` (quotients
and remainders taken axis by axis), without the coordinates of the axes added by the padding.

This is the specification; the code is `kronImpl` (`kron_eq_kronImpl`). -/
@[expose] noncomputable def kron [Mul α] (a b : NDArray α) : NDArray α :=
  ofFn (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
      (padLeft b.shape (Nat.max a.ndim b.ndim))) fun j hj =>
    a[(List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
        (Nat.max a.ndim b.ndim - a.ndim)]'(inBounds_kron_left (by simp only [ndim]; lia)
          (by simp only [ndim]; lia) hj) *
      b[(List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
        (Nat.max a.ndim b.ndim - b.ndim)]'(inBounds_kron_right (by simp only [ndim]; lia)
          (by simp only [ndim]; lia) hj)

/-- The code of `kron` computes `kron`. -/
@[csimp] theorem kron_eq_kronImpl : @kron = @kronImpl := by
  funext α _ _ a b
  apply NDArray.ext (by rw [shape_kronImpl]; rfl)
  intro j _ hj
  rw [getElem_kronImpl]
  exact getElem_ofFn ..

end NDArray

end Numeric
