/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation.Impl
import all Numeric.NDArray.Manipulation.Impl

/-!
# Properties of `Numeric.NDArray.Manipulation.Impl`

The entries of the code of the gathers along an axis, which the `@[csimp]` theorems of
`Numeric.NDArray.Manipulation` use: `getElem_gatherMidImpl` and `getElem_gatherAxisImpl`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem shape_gatherMidImpl (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) :
    (a.gatherMidImpl t P M B S ht hS off).shape = t := by
  rfl

theorem getElem_gatherMidImpl (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) (j : List Nat)
    (hj : InBounds j (a.gatherMidImpl t P M B S ht hS off).shape) :
    (a.gatherMidImpl t P M B S ht hS off)[j] =
      a.toArray[flatIndex t j / (M * B) * S + (off (flatIndex t j % (M * B) / B)
        (Nat.div_lt_of_lt_mul' (Nat.mod_lt_of_lt_mul (ht ▸ flatIndex_lt (by rwa [shape_gatherMidImpl] at hj))))).1 +
        flatIndex t j % (M * B) % B]'(by
          rw [size_toArray]; exact gatherMid_pos_lt hS off (ht ▸ flatIndex_lt (by rwa [shape_gatherMidImpl] at hj))) := by
  rw [getElem_eq_toArray]
  simp only [toArray, gatherMidImpl, Storage.toArray_gather3, Array.getElem_ofFn]

/-- Entry `(p * M + i) * B + b` of `gatherMidImpl` is the entry of `a` at `p * S + off i + b`. -/
private theorem getElem_toArray_gatherMidImpl (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) {p i b : Nat} (hp : p < P) (hi : i < M)
    (hb : b < B) (h : (p * M + i) * B + b < (a.gatherMidImpl t P M B S ht hS off).toArray.size) :
    (a.gatherMidImpl t P M B S ht hS off).toArray[(p * M + i) * B + b] =
      a.toArray[p * S + (off i hi).1 + b]'(by
        rw [size_toArray]; have := Nat.mul_add_add_le_of_mul_le hS hp (off i hi).2; lia) :=
  Storage.getElem_toArray_gather3 a.buf P M B S (by rw [a.size_buf]; exact hS) off hp hi hb _

theorem shape_gatherAxisImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) :
    (a.gatherAxisImpl k hk mid t ht σ).shape = t := by
  unfold gatherAxisImpl gatherAxisAux
  split <;> rfl

theorem getElem_gatherAxisImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) (j : List Nat)
    (hj : InBounds j (a.gatherAxisImpl k hk mid t ht σ).shape) :
    (a.gatherAxisImpl k hk mid t ht σ)[j] =
      a[j.take k ++ (σ (flatIndex mid ((j.drop k).take mid.length))
        (gatherAxis_mid_lt ht hk (by simpa [shape_gatherAxisImpl] using hj))).1 ::
        j.drop (k + mid.length)]'(gatherAxis_inBounds ht hk
          (by simpa [shape_gatherAxisImpl] using hj) (σ _ _).2) := by
  have hj' : InBounds j t := by simpa [shape_gatherAxisImpl] using hj
  have hk' : (a.shape.take k).length = k := by
    simp only [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hk)
  have hjt := hj'
  rw [ht] at hjt
  obtain ⟨h1, h2, h3, e⟩ := hjt.parts
  rw [hk'] at h1 h2 h3 e
  rw [getElem_eq_toArray, getElem_eq_toArray]
  have hflat : flatIndex (a.gatherAxisImpl k hk mid t ht σ).shape j =
      (flatIndex (a.shape.take k) (j.take k) * mid.size + flatIndex mid ((j.drop k).take mid.length))
        * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + mid.length)) := by
    rw [shape_gatherAxisImpl, ht]
    conv => lhs; rw [e]
    exact flatIndex_parts (by rw [h1.length_eq]) h2.length_eq
  simp only [hflat, flatIndex_take_cons_drop hk (h1.length_eq.trans hk')]
  unfold gatherAxisImpl gatherAxisAux
  split
  · rw [getElem_toArray_gatherMidImpl _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
  · rw [getElem_toArray_gatherMidImpl _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
    simp only [Array.getElem_ofFn]

end NDArray

end Numeric
