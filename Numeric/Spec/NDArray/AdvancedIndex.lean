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
    (a.take ind axis hax h).shape = takeShape a.shape ind.shape axis := by
  unfold take takeBy
  exact shape_gatherAxis ..

theorem getElem_take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat) (hj : InBounds j (a.take ind axis hax h).shape) :
    (a.take ind axis hax h)[j] =
      a[j.take axis ++ wrapIndex (a.shape.getD axis 0)
          (ind[(j.drop axis).take ind.ndim]'(takeShape_parts hax (by simpa using hj)).2.1) ::
        j.drop (axis + ind.ndim)]'(take_inBounds hax h (by simpa using hj) (takeShape_parts hax (by simpa using hj)).2.1) := by
  have hax' : axis < a.shape.length := hax
  have hn : a.shape.getD axis 0 = a.shape[axis] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some]
  have e : a.take ind axis hax h = a.takeBy ind axis hax' (a.shape.getD axis 0) hn h := rfl
  rw [getElem_of_eq e]
  refine (getElem_gatherAxis a axis hax' ind.shape _ rfl _ j _).trans ?_
  refine getElem_congr ?_ _
  simp only [ndim, getElem_eq_toArray]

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
    (a.takeAlongAxis ind axis r ha hi hax h).shape = r.set axis (ind.shape.getD axis 0) := by
  unfold takeAlongAxis
  split <;> rfl

@[simp] theorem shape_takeAlongSame (a : NDArray α) (ind : NDArray Int) (t : Shape) (P M B N : Nat)
    (ht : t.size = P * (M * B)) (hind : ind.shape.size = P * (M * B))
    (ha : a.shape.size = P * (N * B)) (h : IndicesIn ind N) :
    (a.takeAlongSame ind t P M B N ht hind ha h).shape = t := by rfl

theorem getElem_toArray_takeAlongSame (a : NDArray α) (ind : NDArray Int) (t : Shape) (P M B N : Nat)
    (ht : t.size = P * (M * B)) (hind : ind.shape.size = P * (M * B))
    (ha : a.shape.size = P * (N * B)) (h : IndicesIn ind N) (k : Nat)
    (hk : k < (a.takeAlongSame ind t P M B N ht hind ha h).toArray.size) :
    (a.takeAlongSame ind t P M B N ht hind ha h).toArray[k] =
      a.toArray[k / (M * B) * (N * B) + wrapIndex N (ind.toArray[k]'(by
          rw [size_toArray, hind]; simpa [ht] using hk)) * B + k % B]'(by
        rw [size_toArray, ha]
        have hk' : k < P * (M * B) := by simpa [ht] using hk
        have h1 := Storage.div_lt_of_lt_mul' hk'
        have h2 := Storage.mod_lt_of_lt_mul' (Storage.mod_lt_of_lt_mul' hk')
        have := takeAlongSame_bound h1 (IndicesIn.wrapIndex_lt_toArray h (i := k) (by
          rw [size_toArray, hind]; exact hk')) h2
        rw [Nat.mod_mul_left_mod] at this
        exact this) := by
  unfold takeAlongSame
  simp only [NDArray.toArray, toArray_takeAlongBuf, Array.getElem_ofFn]

theorem broadcastIndexAux_of_inBounds : {s : Shape} → {j : List Nat} → InBounds j s →
    broadcastIndexAux s j = j
  | [], [], _ => rfl
  | n :: s, x :: js, h => by
    simp only [broadcastIndexAux, List.cons.injEq]
    refine ⟨?_, broadcastIndexAux_of_inBounds h.2⟩
    split
    · have := h.1; lia
    · rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem getElem_takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeAlongAxis ind axis r ha hi hax h).shape) :
    (a.takeAlongAxis ind axis r ha hi hax h)[j] =
      a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
        (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
          (takeAlongAxis_axis_lt ha hi hax) (by simpa using hj))))]'(
        takeAlongAxis_inBounds ha hi hax h (by simpa using hj)) := by
  have hj' : InBounds j (r.set axis (ind.shape.getD axis 0)) := by simpa using hj
  by_cases hs : a.shape.set axis 1 = r ∧ ind.shape.set axis 1 = r
  · have hax' : axis < a.shape.length := hax
    have hai := takeAlong_ind_lt hax hs
    have har : axis < r.length := by rw [← hs.1, List.length_set]; exact hax'
    have hjl : j.length = r.length := by rw [hj'.length_eq, List.length_set]
    have hjax : axis < j.length := by lia
    have e : a.takeAlongAxis ind axis r ha hi hax h = a.takeAlongSame ind
        (r.set axis (ind.shape.getD axis 0)) (Shape.size (r.take axis)) (ind.shape.getD axis 0)
        (Shape.size (r.drop (axis + 1))) (a.shape.getD axis 0)
        (by rw [size_set_of_lt har]) (takeAlong_size hai hs.2) (takeAlong_size hax' hs.1) h := by
      unfold takeAlongAxis
      simp only [hs, and_self, ↓reduceDIte]
    obtain ⟨hp, hb⟩ := hj'.take_drop_of_set har
    have hjk : j[axis] < ind.shape.getD axis 0 := by
      have := hj'.getElem_lt axis hjax
      simpa using this
    have hk : flatIndex (r.set axis (ind.shape.getD axis 0)) j =
        flatIndex (r.take axis) (j.take axis) * (ind.shape.getD axis 0 * Shape.size (r.drop (axis + 1))) +
          (j[axis] * Shape.size (r.drop (axis + 1)) + flatIndex (r.drop (axis + 1)) (j.drop (axis + 1))) := by
      conv => lhs; rw [← List.set_getElem_self (as := j) hjax]
      rw [flatIndex_set_set har hjl, Nat.add_assoc]
    have hind : ind.shape = r.set axis (ind.shape.getD axis 0) := shape_eq_set_of_set hai hs.2
    have hsha : a.shape = r.set axis (a.shape.getD axis 0) := shape_eq_set_of_set hax' hs.1
    have hiv : ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
        (takeAlongAxis_axis_lt ha hi hax) hj') =
        ind.toArray[flatIndex (r.set axis (ind.shape.getD axis 0)) j]'(by
          rw [size_toArray]; conv => rhs; rw [hind]
          exact flatIndex_lt hj') := by
      rw [getElem_eq_toArray]
      congr 1
      rw [broadcastIndexAux_of_inBounds (by rw [hind]; exact hj')]
      conv => lhs; rw [hind]
    have hB : j[axis] * Shape.size (r.drop (axis + 1)) + flatIndex (r.drop (axis + 1)) (j.drop (axis + 1)) <
        ind.shape.getD axis 0 * Shape.size (r.drop (axis + 1)) := by
      have := gatherAxis_off_bound (B := Shape.size (r.drop (axis + 1))) hjk
      have := flatIndex_lt hb
      lia
    rw [getElem_of_eq e, getElem_eq_toArray, getElem_eq_toArray, getElem_toArray_takeAlongSame]
    congr 1
    simp only [shape_takeAlongSame]
    rw [hiv]
    generalize wrapIndex (a.shape.getD axis 0) (ind.toArray[flatIndex (r.set axis (ind.shape.getD axis 0)) j]'(by
      rw [size_toArray]; conv => rhs; rw [hind]
      exact flatIndex_lt hj')) = x
    have e3 : flatIndex (r.set axis (ind.shape.getD axis 0)) j =
        (flatIndex (r.take axis) (j.take axis) * ind.shape.getD axis 0 + j[axis]) *
          Shape.size (r.drop (axis + 1)) + flatIndex (r.drop (axis + 1)) (j.drop (axis + 1)) := by
      rw [hk, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hk, div_of_mul_add hB, ← hk, e3, mod_of_mul_add (flatIndex_lt hb)]
    rw [broadcastIndexAux_of_inBounds (s := a.shape.set axis 1) (by
      have := hj'.set (k := axis) (x := 0) (n := 1) (by lia)
      rwa [List.set_set, ← hs.1, List.set_set] at this), List.set_set]
    conv => rhs; rw [hsha]
    rw [flatIndex_set_set har hjl, Nat.add_assoc]
  · have e : a.takeAlongAxis ind axis r ha hi hax h = ofFn (r.set axis (ind.shape.getD axis 0)) fun j hj =>
        a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
          (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
            (takeAlongAxis_axis_lt ha hi hax) hj)))]'(takeAlongAxis_inBounds ha hi hax h hj) := by
      unfold takeAlongAxis
      simp only [hs, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_ofFn]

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
    (a.maskIndex mask h).shape = (nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim := by
  show (maskPositions mask).size :: _ = _
  rw [size_maskPositions]

theorem getElem_maskIndex (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape)
    (j : List Nat) (hj : InBounds j (a.maskIndex mask h).shape) :
    (a.maskIndex mask h)[j] =
      a[(nonzeroIndicesBy id mask)[j.headD 0]'(by
          match j, hj with
          | _ :: _, hj => exact Nat.lt_of_lt_of_eq hj.1 (size_maskPositions mask)) ++ j.tail]'(
        maskIndex_inBounds h (by simpa using hj)) := by
  match j, hj with
  | k :: rest, hj =>
    have hk : k < (maskPositions mask).size := hj.1
    have hrest : InBounds rest (a.shape.drop mask.ndim) := hj.2
    have hpos := maskPositions_lt mask k hk
    have hsplit : mask.shape ++ a.shape.drop mask.ndim = a.shape := by
      rw [← h, List.take_append_drop]
    have hidx : (nonzeroIndicesBy id mask)[k]'(Nat.lt_of_lt_of_eq hk (size_maskPositions mask)) =
        unflattenIndex mask.shape (maskPositions mask)[k] := by
      simp only [nonzeroIndicesBy_eq_maskPositions, List.getElem_map, Array.getElem_toList]
    have e1 : flatIndex (a.maskIndex mask h).shape (k :: rest) =
        (0 * (maskPositions mask).size + k) * Shape.size (a.shape.drop mask.ndim) +
          flatIndex (a.shape.drop mask.ndim) rest := by
      rw [shape_maskIndex, flatIndex_cons_cons]
      simp
    have e2 : flatIndex a.shape (unflattenIndex mask.shape (maskPositions mask)[k] ++ rest) =
        0 * a.shape.size + (maskPositions mask)[k] * Shape.size (a.shape.drop mask.ndim) +
          flatIndex (a.shape.drop mask.ndim) rest := by
      conv => lhs; rw [← hsplit]
      rw [flatIndex_append (by simp), flatIndex_unflattenIndex hpos]
      simp
    rw [getElem_eq_toArray, getElem_eq_toArray]
    simp only [List.headD_cons, List.tail_cons, hidx, e1, e2]
    unfold maskIndex maskIndexBy
    exact getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (by lia) hk (flatIndex_lt hrest) _

theorem maskIndex?_eq {a : NDArray α} {mask : NDArray Bool} (h : a.shape.take mask.ndim = mask.shape) :
    a.maskIndex? mask = some (a.maskIndex mask h) := by
  simp only [maskIndex?, h, ↓reduceDIte]

end NDArray

end Numeric
