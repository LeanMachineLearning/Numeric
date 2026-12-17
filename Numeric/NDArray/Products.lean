/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Linalg
public import Numeric.NDArray.Dims
import all Numeric.NDArray.Linalg
import all Numeric.NDArray.Dims

/-!
# `dot`, `inner`, `vdot` and `kron`

* `dot?` is NumPy's `dot(a, b)`: the product with a 0-dimensional array; otherwise the sum over the
  last axis of `a` and the second-to-last axis of `b` (the only axis if `b` is 1-dimensional), by
  `tensordotAxes?`.
* `inner?` is NumPy's `inner(a, b)`: the sum over the last axes of `a` and `b`.
* `vdot?` is NumPy's `vdot(a, b)`: the sum of the products of the conjugates of the entries of the
  flattened `a` with the entries of the flattened `b` (`vdotCore?` without the conjugation).
* `kron` is NumPy's `kron(a, b)`: with the shapes padded on the left by `1`s to the same number of
  axes, the entry at `(i_k * n_k + j_k)_k` is `a[i] * b[j]` (`n` the shape of `b`). It is the broadcast
  product of `a` and `b` reshaped with interleaved axes, reshaped to the products of the shapes.
-/

public section

universe u

namespace Numeric

/-- The axes of `s` and `t` interleaved: `[s₀, t₀, s₁, t₁, …]`. -/
@[expose] def interleaveShapes : Shape → Shape → Shape
  | x :: s, y :: t => x :: y :: interleaveShapes s t
  | _, _ => []


theorem size_interleaveShapes_ones : (s : Shape) →
    Shape.size (interleaveShapes s (List.replicate s.length 1)) = Shape.size s
  | [] => rfl
  | x :: s => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, Shape.size_cons,
      size_interleaveShapes_ones s, Nat.one_mul]

theorem size_interleaveShapes_ones_left : (s : Shape) →
    Shape.size (interleaveShapes (List.replicate s.length 1) s) = Shape.size s
  | [] => rfl
  | x :: s => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, Shape.size_cons,
      size_interleaveShapes_ones_left s, Nat.one_mul]

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `dot(a, b)`. `none` where NumPy raises: the summed axes have different lengths. -/
def dot? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
  else if b.ndim = 1 then tensordotAxes? a b [-1] [0]
  else tensordotAxes? a b [-1] [-2]

/-- NumPy's `inner(a, b)`. `none` where NumPy raises: the last axes have different lengths. -/
def inner? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
  else tensordotAxes? a b [-1] [-1]

/-- `vdot` without the conjugation: the sum of the products of the entries of `a` and `b` in
row-major order. `none` if the arrays have different sizes. -/
def vdotCore? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.shape.size = b.shape.size then tensordotAxes? a.ravel b.ravel [0] [0] else none

/-- NumPy's `vdot(a, b)`: the sum of the products of the conjugates of the entries of `a` with the
entries of `b`, in row-major order. `none` if the arrays have different sizes. On real entries the
conjugation does nothing. -/
def vdot? [Add α] [Mul α] [Zero α] [Conjugate α] (a b : NDArray α) : Option (NDArray α) :=
  vdotCore? a.conjugate b

/-- NumPy's `kron(a, b)`. -/
def kron [Mul α] (a b : NDArray α) : NDArray α :=
  let n := Nat.max a.ndim b.ndim
  let sa := padLeft a.shape n
  let sb := padLeft b.shape n
  let a' := a.reshape (interleaveShapes sa (List.replicate sa.length 1))
    (by rw [size_interleaveShapes_ones, size_padLeft])
  let b' := b.reshape (interleaveShapes (List.replicate sb.length 1) sb)
    (by rw [size_interleaveShapes_ones_left, size_padLeft])
  match h : broadcastShapes a'.shape b'.shape with
  | some r =>
    let p := zipWith (· * ·) a' b' r h
    if hs : Shape.size (List.zipWith (· * ·) sa sb) = p.shape.size then
      p.reshape (List.zipWith (· * ·) sa sb) hs
    else p
  | none => a

end NDArray

end Numeric
