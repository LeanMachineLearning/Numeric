/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Products
public import Numeric.Spec.NDArray.Broadcast
import all Numeric.NDArray.Products
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Products`

`dot?`, `inner?` and `vdot?` are `tensordotAxes?` with NumPy's axes, or the broadcast product with a
0-dimensional array. `kron` is the broadcast product of the arrays reshaped with interleaved axes,
reshaped to the products of the padded shapes (`kron_eq`): the broadcast never fails
(`broadcastShapes_interleave`).
-/

public section

universe u

namespace Numeric

open Shape

theorem broadcastCombine_interleave : {s t : Shape} → s.length = t.length →
    broadcastCombine (interleaveShapes s (List.replicate s.length 1))
      (interleaveShapes (List.replicate t.length 1) t) = some (interleaveShapes s t)
  | [], [], _ => rfl
  | x :: s, y :: t, h => by
    have ih := broadcastCombine_interleave (s := s) (t := t) (by simpa using h)
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, broadcastCombine, ih]
    by_cases hy : y = 1
    · subst hy; simp
    · simp [hy]

theorem length_interleaveShapes : {s t : Shape} → s.length = t.length →
    (interleaveShapes s t).length = 2 * s.length
  | [], [], _ => rfl
  | x :: s, y :: t, h => by
    simp only [interleaveShapes, List.length_cons, length_interleaveShapes (s := s) (t := t)
      (by simpa using h)]
    lia

/-- The arrays reshaped with interleaved axes broadcast to the interleaved shapes. -/
theorem broadcastShapes_interleave {s t : Shape} (h : s.length = t.length) :
    broadcastShapes (interleaveShapes s (List.replicate s.length 1))
      (interleaveShapes (List.replicate t.length 1) t) = some (interleaveShapes s t) := by
  have h1 : (interleaveShapes s (List.replicate s.length 1)).length = 2 * s.length :=
    length_interleaveShapes (by simp)
  have h2 : (interleaveShapes (List.replicate t.length 1) t).length = 2 * s.length := by
    rw [length_interleaveShapes (by simp)]; simp [h]
  unfold broadcastShapes
  rw [h1, h2, Nat.max_self]
  have hp : ∀ u : Shape, u.length = 2 * s.length → padLeft u (2 * s.length) = u := by
    intro u hu; simp [padLeft, hu]
  rw [hp _ h1, hp _ h2]
  exact broadcastCombine_interleave h

theorem size_interleaveShapes : {s t : Shape} → s.length = t.length →
    Shape.size (interleaveShapes s t) = Shape.size (List.zipWith (· * ·) s t)
  | [], [], _ => rfl
  | x :: s, y :: t, h => by
    simp only [interleaveShapes, List.zipWith_cons_cons, size_cons,
      size_interleaveShapes (s := s) (t := t) (by simpa using h), Nat.mul_assoc]

namespace NDArray

variable {α : Type u} [Storage α]

theorem dot?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    a.dot? b = if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
      else if b.ndim = 1 then tensordotAxes? a b [-1] [0]
      else tensordotAxes? a b [-1] [-2] := by
  rfl

theorem inner?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    a.inner? b = if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
      else tensordotAxes? a b [-1] [-1] := by
  rfl

theorem vdot?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    a.vdot? b = if a.shape.size = b.shape.size then tensordotAxes? a.ravel b.ravel [0] [0]
      else none := by
  rfl

/-- The shape of `kron`: the products of the lengths of the axes, after padding the shapes on the
left by `1`s to the same number of axes. -/
@[simp] theorem shape_kron [Mul α] (a b : NDArray α) :
    (a.kron b).shape = List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
      (padLeft b.shape (Nat.max a.ndim b.ndim)) := by
  have hl : (padLeft a.shape (Nat.max a.ndim b.ndim)).length =
      (padLeft b.shape (Nat.max a.ndim b.ndim)).length := by
    simp only [length_padLeft, ndim]; lia
  unfold kron
  dsimp only
  split
  · rename_i r h
    rw [shape_reshape, shape_reshape, broadcastShapes_interleave (by simpa using hl)] at h
    cases h
    have hs : Shape.size (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
        (padLeft b.shape (Nat.max a.ndim b.ndim))) = Shape.size (interleaveShapes
          (padLeft a.shape (Nat.max a.ndim b.ndim)) (padLeft b.shape (Nat.max a.ndim b.ndim))) :=
      (size_interleaveShapes hl).symm
    simp only [shape_zipWith, hs, ↓reduceDIte, shape_reshape]
  · rename_i h
    rw [shape_reshape, shape_reshape, broadcastShapes_interleave (by simpa using hl)] at h
    cases h

end NDArray

end Numeric
