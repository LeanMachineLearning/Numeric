/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.AdvancedIndex.Impl
import all Numeric.NDArray.AdvancedIndex.Impl
public import Numeric.ForLean.Fold
public import Numeric.NDArray.Search
public import Numeric.Properties.NDArray.Search
public import Numeric.NDArray.Index
public import Numeric.Properties.NDArray.Index
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Index
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort

/-!
# Properties of `Numeric.NDArray.AdvancedIndex.Impl`

What the code of advanced indexing computes, which the `@[csimp]` theorems of
`Numeric.NDArray.AdvancedIndex` use: the entries of `takeImpl`, `takeAlongAxisImpl` and
`maskIndexImpl` (`getElem_takeImpl`, `getElem_takeAlongAxisImpl`, `getElem_maskIndexImpl`), and the
writes of `scatterBlocks` (`toArray_scatterBlocks`), which perform those of a `scatter` in the same
order (`scatter_eq_scatterBlocks`).
-/

public section

universe u v

namespace Numeric

open Shape

theorem allInImpl_iff (xs : Array Int) (lo hi : Int) :
    allInImpl xs lo hi = true ↔ ∀ x ∈ xs.toList, lo ≤ x ∧ x < hi := by
  rw [allInImpl, ufold_eq_fold, Nat.fold_and_le_and_lt_eq_true_iff xs lo hi xs.size (Nat.le_refl _)]
  constructor
  · intro h x hx
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hx
    simpa using h i (by simpa using hi')
  · intro h i hi'
    exact h _ (by simp)

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_takeImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.takeImpl ind axis hax h).shape = takeShape a.shape ind.shape axis := by
  unfold takeImpl takeBy
  exact shape_gatherAxis ..

theorem getElem_takeImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeImpl ind axis hax h).shape) :
    (a.takeImpl ind axis hax h)[j] =
      a[j.take axis ++ wrapIndex (a.shape.getD axis 0)
          (ind[(j.drop axis).take ind.ndim]'(takeShape_parts hax (by simpa using hj)).2.1) ::
        j.drop (axis + ind.ndim)]'(take_inBounds hax h (by simpa using hj)
          (takeShape_parts hax (by simpa using hj)).2.1) := by
  have hax' : axis < a.shape.length := hax
  have hn : a.shape.getD axis 0 = a.shape[axis] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some]
  have e : a.takeImpl ind axis hax h = a.takeBy ind axis hax' (a.shape.getD axis 0) hn h := rfl
  rw [getElem_of_eq e]
  refine (getElem_gatherAxis a axis hax' ind.shape _ rfl _ j _).trans ?_
  refine getElem_congr ?_ _
  simp only [ndim, getElem_eq_toArray]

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
        have h1 := Nat.div_lt_of_lt_mul' hk'
        have h2 := Nat.mod_lt_of_lt_mul (Nat.mod_lt_of_lt_mul hk')
        have := Nat.mul_mul_add_mul_add_lt_mul_mul h1 (IndicesIn.wrapIndex_lt_toArray h (i := k) (by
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

@[simp] theorem shape_takeAlongAxisImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.takeAlongAxisImpl ind axis r ha hi hax h).shape = r.set axis (ind.shape.getD axis 0) := by
  unfold takeAlongAxisImpl
  split <;> rfl

theorem getElem_takeAlongAxisImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeAlongAxisImpl ind axis r ha hi hax h).shape) :
    (a.takeAlongAxisImpl ind axis r ha hi hax h)[j] =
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
    have e : a.takeAlongAxisImpl ind axis r ha hi hax h = a.takeAlongSame ind
        (r.set axis (ind.shape.getD axis 0)) (Shape.size (r.take axis)) (ind.shape.getD axis 0)
        (Shape.size (r.drop (axis + 1))) (a.shape.getD axis 0)
        (by rw [size_set_of_lt har]) (takeAlong_size hai hs.2) (takeAlong_size hax' hs.1) h := by
      unfold takeAlongAxisImpl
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
      have := Nat.mul_add_le_mul_of_lt (n := Shape.size (r.drop (axis + 1))) hjk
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
    rw [hk, Nat.mul_add_div_of_lt hB, ← hk, e3, Nat.mul_add_mod_of_lt (flatIndex_lt hb)]
    rw [broadcastIndexAux_of_inBounds (s := a.shape.set axis 1) (by
      have := hj'.set (k := axis) (x := 0) (n := 1) (by lia)
      rwa [List.set_set, ← hs.1, List.set_set] at this), List.set_set]
    conv => rhs; rw [hsha]
    rw [flatIndex_set_set har hjl, Nat.add_assoc]
  · have e : a.takeAlongAxisImpl ind axis r ha hi hax h = ofFn (r.set axis (ind.shape.getD axis 0)) fun j hj =>
        a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
          (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
            (takeAlongAxis_axis_lt ha hi hax) hj)))]'(takeAlongAxis_inBounds ha hi hax h hj) := by
      unfold takeAlongAxisImpl
      simp only [hs, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_ofFn]

theorem nonzeroIndicesBy_eq_maskPositionsImpl (mask : NDArray Bool) :
    nonzeroIndicesBy id mask = (maskPositionsImpl mask).toList.map (unflattenIndex mask.shape) := by
  rw [toList_maskPositionsImpl, List.map_map]
  rfl

theorem size_maskPositionsImpl (mask : NDArray Bool) :
    (maskPositionsImpl mask).size = (nonzeroIndicesBy id mask).length := by
  rw [nonzeroIndicesBy_eq_maskPositionsImpl, List.length_map, Array.length_toList]

@[simp] theorem shape_maskIndexImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) :
    (a.maskIndexImpl mask h).shape = (nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim := by
  show (maskPositionsImpl mask).size :: _ = _
  rw [size_maskPositionsImpl]

theorem getElem_maskIndexImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (j : List Nat)
    (hj : InBounds j (a.maskIndexImpl mask h).shape) :
    (a.maskIndexImpl mask h)[j] =
      a[(nonzeroIndicesBy id mask)[j.headD 0]'(by
          match j, hj with
          | _ :: _, hj => exact Nat.lt_of_lt_of_eq hj.1 (size_maskPositionsImpl mask)) ++ j.tail]'(
        maskIndex_inBounds h (by simpa using hj)) := by
  match j, hj with
  | k :: rest, hj =>
    have hk : k < (maskPositionsImpl mask).size := hj.1
    have hrest : InBounds rest (a.shape.drop mask.ndim) := hj.2
    have hpos := maskPositionsImpl_lt mask k hk
    have hsplit : mask.shape ++ a.shape.drop mask.ndim = a.shape := by
      rw [← h, List.take_append_drop]
    have hidx : (nonzeroIndicesBy id mask)[k]'(Nat.lt_of_lt_of_eq hk (size_maskPositionsImpl mask)) =
        unflattenIndex mask.shape (maskPositionsImpl mask)[k] := by
      simp only [nonzeroIndicesBy_eq_maskPositionsImpl, List.getElem_map, Array.getElem_toList]
    have e1 : flatIndex (a.maskIndexImpl mask h).shape (k :: rest) =
        (0 * (maskPositionsImpl mask).size + k) * Shape.size (a.shape.drop mask.ndim) +
          flatIndex (a.shape.drop mask.ndim) rest := by
      rw [shape_maskIndexImpl, flatIndex_cons_cons]
      simp
    have e2 : flatIndex a.shape (unflattenIndex mask.shape (maskPositionsImpl mask)[k] ++ rest) =
        0 * a.shape.size + (maskPositionsImpl mask)[k] * Shape.size (a.shape.drop mask.ndim) +
          flatIndex (a.shape.drop mask.ndim) rest := by
      conv => lhs; rw [← hsplit]
      rw [flatIndex_append (by simp), flatIndex_unflattenIndex hpos]
      simp
    rw [getElem_eq_toArray, getElem_eq_toArray]
    simp only [List.headD_cons, List.tail_cons, hidx, e1, e2]
    unfold maskIndexImpl maskIndexBy
    exact getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (by lia) hk (flatIndex_lt hrest) _

@[simp] theorem shape_scatterBlocks (a : NDArray α) (C Q R : Nat) (hC : a.shape.size = C * R)
    (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) :
    (a.scatterBlocks C Q R hC blk val).shape = a.shape := by rfl

/-- `scatterBlocks` writes the values block by block, in order. -/
theorem toArray_scatterBlocks (a : NDArray α) (C Q R : Nat) (hC : a.shape.size = C * R)
    (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) :
    (a.scatterBlocks C Q R hC blk val).toArray = Nat.fold (Q * R) (fun k hk acc =>
      acc.setIfInBounds ((blk (k / R) (Nat.div_lt_of_lt_mul' hk)).1 * R + k % R)
        (val (k / R) (Nat.div_lt_of_lt_mul' hk) (k % R) (Nat.mod_lt_of_lt_mul hk)))
      a.toArray := by
  simp only [toArray, scatterBlocks]
  split
  · rename_i hR
    subst hR
    simp only [Storage.scatterSingles, ufold_eq_fold, Nat.mul_one, Nat.div_one, Nat.mod_one,
      Nat.add_zero]
    rw [Nat.fold_congr (Nat.mul_one Q)]
    refine Nat.apply_fold_eq_fold
      (fun c : {c : Storage.Buf α // Storage.size c = Storage.size a.buf} => Storage.toArray c.1)
      _ _ _ ?_ _
    intro k hk c
    simp only [Storage.toArray_set, Array.setIfInBounds_def]
    split
    · rfl
    · rename_i hn
      exact absurd (by
        have := (blk k hk).2
        rw [← Storage.size_eq, c.2, a.size_buf, hC]; lia) hn
  · simp only [Storage.toArray_scatterRows]

/-- A `scatter` whose writes are those of `scatterBlocks`, in the same order: the entry `q * R + l` of
the selection `t`, in row-major order, writes `val q l` at the position `blk q * R + l`. -/
theorem scatter_eq_scatterBlocks (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α)
    (C Q R : Nat) (hC : a.shape.size = C * R) (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) (ht : Shape.size t = Q * R)
    (hpos : ∀ q (hq : q < Q) l, l < R →
      flatIndex a.shape (g (unflattenIndex t (q * R + l))) = (blk q hq).1 * R + l)
    (hval : ∀ q (hq : q < Q) l (hl : l < R) (hj : InBounds (unflattenIndex t (q * R + l)) t),
      f (unflattenIndex t (q * R + l)) hj = val q hq l hl) :
    a.scatter t g hg f = a.scatterBlocks C Q R hC blk val := by
  refine ext_iff'.2 ⟨rfl, ?_⟩
  rw [toArray_scatter, toArray_scatterBlocks, Nat.fold_congr ht]
  congr 1
  funext k hk acc
  have e : k / R * R + k % R = k := Nat.div_add_mod' k R
  have hq := Nat.div_lt_of_lt_mul' hk
  have hl := Nat.mod_lt_of_lt_mul hk
  have h1 := hpos (k / R) hq (k % R) hl
  rw [e] at h1
  rw [h1]
  congr 1
  exact (apply_congr f (congrArg (unflattenIndex t) e.symm) _).trans (hval _ hq _ hl _)

end NDArray

end Numeric
