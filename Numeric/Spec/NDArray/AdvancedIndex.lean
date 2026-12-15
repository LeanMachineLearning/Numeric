/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.AdvancedIndex
public import Numeric.Spec.NDArray.Search
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort

/-!
# Properties of `Numeric.NDArray.AdvancedIndex`

The theorems about the definitions of `Numeric.NDArray.AdvancedIndex`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.AdvancedIndex`.
-/

public section


universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.take ind axis hax h).shape = takeShape a.shape ind.shape axis := by rfl

theorem getElem_take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat) (hj : InBounds j (a.take ind axis hax h).shape) :
    (a.take ind axis hax h)[j] =
      a[j.take axis ++ wrapIndex (a.shape.getD axis 0)
          (ind[(j.drop axis).take ind.ndim]'(takeShape_parts hax (by simpa using hj)).2.1) ::
        j.drop (axis + ind.ndim)]'(take_inBounds hax h (by simpa using hj) (takeShape_parts hax (by simpa using hj)).2.1) := by
  simp [take]

/-- `take?` succeeds along a valid axis of an array with axes, with valid indices. -/
theorem take?_eq {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (h : IndicesIn ind (a.shape.getD k 0)) :
    a.take? ind (some ax) = some (a.take ind k (normalizeAxis_lt hk) h) := by
  simp only [take?, hnd, ↓reduceIte, hk, normalizeAxis_lt hk, ↓reduceDIte, h]

theorem indexArray?_eq {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hk : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : a.indexArray? ind axis = some (a.take ind axis hk h) := by
  simp only [indexArray?, hk, h, ↓reduceDIte]

/-! ### `take_along_axis` -/

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.takeAlongAxis ind axis r ha hi hax h).shape = r.set axis (ind.shape.getD axis 0) := by rfl

theorem getElem_takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeAlongAxis ind axis r ha hi hax h).shape) :
    (a.takeAlongAxis ind axis r ha hi hax h)[j] =
      a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
        (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
          (takeAlongAxis_axis_lt ha hi hax) (by simpa using hj))))]'(
        takeAlongAxis_inBounds ha hi hax h (by simpa using hj)) := by
  simp [takeAlongAxis]

/-- `takeAlongAxis?` succeeds along a valid axis, with shapes that broadcast and valid indices. -/
theorem takeAlongAxis?_eq {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} {r : Shape}
    (hnd : a.ndim = ind.ndim) (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = some r)
    (h : IndicesIn ind (a.shape.getD k 0)) :
    a.takeAlongAxis? ind (some ax) = some (a.takeAlongAxis ind k r (broadcastCombine_spec hr).1
      (broadcastCombine_spec hr).2 (normalizeAxis_lt hk) h) := by
  have hlt : k < a.ndim := normalizeAxis_lt hk
  simp only [takeAlongAxis?, eq_true hnd, ↓reduceIte, hk, Option.map_some, hlt, ↓reduceDIte]
  split
  · rename_i h'; rw [hr] at h'; cases h'
  · rename_i r' h'
    rw [hr] at h'
    cases h'
    simp only [h, ↓reduceDIte]

@[simp] theorem shape_maskIndex (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) :
    (a.maskIndex mask h).shape = (nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim := by rfl

theorem getElem_maskIndex (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape)
    (j : List Nat) (hj : InBounds j (a.maskIndex mask h).shape) :
    (a.maskIndex mask h)[j] =
      a[(nonzeroIndicesBy id mask)[j.headD 0]'(by
          match j, hj with
          | _ :: _, hj => exact hj.1) ++ j.tail]'(maskIndex_inBounds h (by simpa using hj)) := by
  simp [maskIndex]

theorem maskIndex?_eq {a : NDArray α} {mask : NDArray Bool} (h : a.shape.take mask.ndim = mask.shape) :
    a.maskIndex? mask = some (a.maskIndex mask h) := by
  simp only [maskIndex?, h, ↓reduceDIte]

end NDArray

end Numeric
