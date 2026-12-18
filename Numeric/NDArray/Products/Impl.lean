/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join

/-!
# The code of `kron`

`kronImpl` computes `NDArray.kron` (`Numeric.NDArray.Products`, where the `@[csimp]` theorem
`kron_eq_kronImpl` substitutes it): the broadcast product of `a` and `b` reshaped with interleaved
axes (`interleaveShapes`), reshaped to the products of the padded shapes. The theorems about it are
in `Numeric.Properties.NDArray.Products.Impl`.
-/

public section

universe u

namespace Numeric

open Shape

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

/-- `kron` as the broadcast product of `a` and `b` reshaped with interleaved axes, reshaped to the
products of the padded shapes. -/
def kronImpl [Mul α] (a b : NDArray α) : NDArray α :=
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
