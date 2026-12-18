/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Utility.Impl
import all Numeric.NDArray.Utility.Impl

/-!
# Properties of the code of `diffStep`

`getElem_diffStepImpl` gives the entries of `diffStepImpl`: those of the specification `diffStep`
of `Numeric.NDArray.Utility`, whose `@[csimp]` theorem uses it.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_diffStepImpl (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) :
    (diffStepImpl f a ax hax).shape = a.shape.set ax (a.shape[ax]'hax - 1) := by
  rfl

theorem getElem_diffStepImpl (f : α → α → α) (a : NDArray α) (ax : Nat) (hax : ax < a.shape.length)
    (j : List Nat) (hj : InBounds j (diffStepImpl f a ax hax).shape) :
    (diffStepImpl f a ax hax)[j] =
      f (a[j.set ax (j.getD ax 0 + 1)]'(diffStep_inBounds_succ hax (by simpa using hj)))
        (a[j]'(diffStep_inBounds hax (by simpa using hj))) := by
  have hj' : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1)) := hj
  have hax' : ax < a.shape.length := hax
  have hjl : j.length = a.shape.length := by rw [hj'.length_eq, List.length_set]
  have haxj : ax < j.length := by rw [hjl]; exact hax
  obtain ⟨-, hb⟩ := hj'.take_drop_of_set hax'
  have hx := diffStep_getD_lt hax hj'
  have hr := flatIndex_lt hb
  have hout : flatIndex (a.shape.set ax (a.shape[ax] - 1)) j =
      flatIndex (a.shape.take ax) (j.take ax) * ((a.shape[ax] - 1) *
        Shape.size (a.shape.drop (ax + 1))) + (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    conv => lhs; rw [← List.set_getElem_self haxj]
    rw [flatIndex_set_set hax' hjl, ← List.getElem_eq_getD (h := haxj) 0, Nat.add_assoc]
  have hsucc : flatIndex a.shape (j.set ax (j.getD ax 0 + 1)) =
      flatIndex (a.shape.take ax) (j.take ax) * (a.shape[ax] * Shape.size (a.shape.drop (ax + 1))) +
        Shape.size (a.shape.drop (ax + 1)) + (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    have := flatIndex_set_set hax' hjl (a.shape[ax]) (j.getD ax 0 + 1)
    simp only [List.set_getElem_self] at this
    rw [this, Nat.succ_mul]
    lia
  have hself : flatIndex a.shape j =
      flatIndex (a.shape.take ax) (j.take ax) * (a.shape[ax] * Shape.size (a.shape.drop (ax + 1))) +
        (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    have := flatIndex_set_set hax' hjl (a.shape[ax]) (j.getD ax 0)
    simp only [List.set_getElem_self, ← List.getElem_eq_getD (h := haxj) 0] at this
    rw [this, ← List.getElem_eq_getD (h := haxj) 0, Nat.add_assoc]
  have hm : j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
      flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1)) <
      (a.shape[ax] - 1) * Shape.size (a.shape.drop (ax + 1)) := by
    have : (j.getD ax 0 + 1) * Shape.size (a.shape.drop (ax + 1)) ≤
        (a.shape[ax] - 1) * Shape.size (a.shape.drop (ax + 1)) :=
      Nat.mul_le_mul_right _ (by lia)
    rw [Nat.succ_mul] at this
    lia
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := a)]
  simp only [toArray, diffStepImpl, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · apply getElem_congr_idx
    rw [hsucc, hout, Nat.mul_add_div_of_lt hm, Nat.mul_add_mod_of_lt hm]
  · apply getElem_congr_idx
    rw [hself, hout, Nat.mul_add_div_of_lt hm, Nat.mul_add_mod_of_lt hm]

end NDArray

end Numeric
