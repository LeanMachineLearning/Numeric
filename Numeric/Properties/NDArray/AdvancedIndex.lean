/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.AdvancedIndex.Impl
public import Numeric.Properties.NDArray.Search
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
# Properties of `Numeric.NDArray.AdvancedIndex`

The theorems about the definitions of `Numeric.NDArray.AdvancedIndex`: the shapes and the entries of
their results, when they succeed, and their other properties. The definitions, and the lemmas their
code needs, are in `Numeric.NDArray.AdvancedIndex`, `Numeric.NDArray.AdvancedIndex.Defs` and
`Numeric.NDArray.AdvancedIndex.Impl` (the code of the specifications).

* `take`: `shape_take`, `getElem_take`; `take?` along an axis: `isSome_take?_iff` (valid indices, or
  an empty selection), `shape_of_take?`, `getElem_of_take?`, `take?_eq_dite`; without an axis or for a
  0-dimensional array, on the flattened array (`take?_none`, `take?_of_ndim_eq_zero`); `take!_eq`.
  `isSome_indexArray?_iff`, `indexArray?_eq`.
* `take_along_axis`: `shape_takeAlongAxis`, `getElem_takeAlongAxis`; `takeAlongAxis?`:
  `isSome_takeAlongAxis?_iff`, `takeAlongAxis?_eq_none_of_ndim`, `takeAlongAxis?_eq_none_of_broadcast`,
  `shape_of_takeAlongAxis?`, `getElem_of_takeAlongAxis?`, `takeAlongAxis?_none`; `takeAlongAxis!_eq`.
* Boolean masks: `shape_maskIndex`, `getElem_maskIndex`; `isSome_maskIndex?_iff` (`maskCompatible`),
  `shape_of_maskIndex?`, `getElem_of_maskIndex?`, `maskIndex!_eq`.
* Assignment with a mask: `getElem_setMask_of_mem`, `getElem_setMask_of_not_mem`,
  `getElem_fillMask_of_mem`, `getElem_fillMask_of_not_mem`, `setMask?_eq`, `fillMask?_eq`,
  `fillMask?_eq_of_compatible`, `setMask!_eq`, `fillMask!_eq`.
* Assignment with an index array: `getElem_setIndexArray_of_last` (the last write wins),
  `getElem_setIndexArray_of_forall_ne`, `getElem_fillIndexArray_of_mem`,
  `getElem_fillIndexArray_of_forall_ne`, `setIndexArray?_eq`, `fillIndexArray?_eq`,
  `setIndexArray!_eq`, `fillIndexArray!_eq`.
-/

public section

universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.take ind axis hax h).shape = takeShape a.shape ind.shape axis := by
  rfl

theorem getElem_take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat) (hj : InBounds j (a.take ind axis hax h).shape) :
    (a.take ind axis hax h)[j] =
      a[j.take axis ++ wrapIndex (a.shape.getD axis 0)
          (ind[(j.drop axis).take ind.ndim]'(takeShape_parts hax (by simpa using hj)).2.1) ::
        j.drop (axis + ind.ndim)]'(take_inBounds hax h (by simpa using hj) (takeShape_parts hax (by simpa using hj)).2.1) := by
  simp only [take, getElem_gather]
  exact getElem_congr (takeSource_eq hax _ hj) _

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
  rfl

theorem getElem_takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeAlongAxis ind axis r ha hi hax h).shape) :
    (a.takeAlongAxis ind axis r ha hi hax h)[j] =
      a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
        (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
          (takeAlongAxis_axis_lt ha hi hax) (by simpa using hj))))]'(
        takeAlongAxis_inBounds ha hi hax h (by simpa using hj)) := by
  simp only [takeAlongAxis, getElem_ofFn]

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
  rfl

theorem getElem_maskIndex (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape)
    (j : List Nat) (hj : InBounds j (a.maskIndex mask h).shape) :
    (a.maskIndex mask h)[j] =
      a[(nonzeroIndicesBy id mask)[j.headD 0]'(by
          match j, hj with
          | _ :: _, hj => exact hj.1) ++ j.tail]'(
        maskIndex_inBounds h (by simpa using hj)) := by
  match j, hj with
  | k :: rest, hj =>
    simp only [maskIndex, getElem_gather]
    have hk : k < (nonzeroIndicesBy id mask).length := hj.1
    refine getElem_congr ?_ _
    show (nonzeroIndicesBy id mask).getD k [] ++ rest = (nonzeroIndicesBy id mask)[k] ++ rest
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem maskIndex?_eq {a : NDArray α} {mask : NDArray Bool} (h : a.shape.take mask.ndim = mask.shape) :
    a.maskIndex? mask = some (a.maskIndex mask h) := by
  simp only [maskIndex?, h, ↓reduceDIte]

/-! ### Assignment -/

theorem eq_of_mul_add_eq {R x y x' y' : Nat} (hy : y < R) (hy' : y' < R)
    (h : x * R + y = x' * R + y') : x = x' ∧ y = y' := by
  have e1 := Nat.mul_add_div_of_lt (a := x) hy
  have e2 := Nat.mul_add_div_of_lt (a := x') hy'
  have e3 := Nat.mul_add_mod_of_lt (a := x) hy
  have e4 := Nat.mul_add_mod_of_lt (a := x') hy'
  rw [h] at e1 e3
  exact ⟨e1.symm.trans e2, e3.symm.trans e4⟩

/-- An entry of a block written by `scatterBlocks` is the last value written to it. -/
theorem getElem_toArray_scatterBlocks_of_last (a : NDArray α) (C Q R : Nat)
    (hC : a.shape.size = C * R) (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) {c r q : Nat} (hr : r < R) (hq : q < Q)
    (hblk : (blk q hq).1 = c) (hlast : ∀ q' (hq' : q' < Q), q < q' → (blk q' hq').1 ≠ c)
    (hx : c * R + r < (a.scatterBlocks C Q R hC blk val).toArray.size) :
    (a.scatterBlocks C Q R hC blk val).toArray[c * R + r] = val q hq r hr := by
  rw [_root_.getElem_congr_coll (toArray_scatterBlocks ..)]
  have hk : q * R + r < Q * R := Nat.mul_add_lt_mul_of_lt_of_lt' hq hr
  have e1 : (q * R + r) / R = q := Nat.mul_add_div_of_lt hr
  have e2 : (q * R + r) % R = r := Nat.mul_add_mod_of_lt hr
  have key : ∀ (q₁ q₂ : Nat) (h₁ : q₁ < Q) (h₂ : q₂ < Q) (r₁ r₂ : Nat) (hr₁ : r₁ < R) (hr₂ : r₂ < R),
      q₁ = q₂ → r₁ = r₂ → (blk q₁ h₁).1 * R + r₁ = (blk q₂ h₂).1 * R + r₂ ∧
        val q₁ h₁ r₁ hr₁ = val q₂ h₂ r₂ hr₂ := by
    intro q₁ q₂ h₁ h₂ r₁ r₂ hr₁ hr₂ e e'
    subst e e'
    exact ⟨rfl, rfl⟩
  have hk' := key _ _ (Nat.div_lt_of_lt_mul' hk) hq _ _ (Nat.mod_lt_of_lt_mul hk) hr e1 e2
  refine (Nat.getElem_fold_setIfInBounds_of_last _ _ _ _ _ _ (q * R + r) hk ?_ ?_).trans hk'.2
  · rw [hk'.1, hblk]
  · intro k' hk' hkk' e
    have hm := Nat.mod_lt_of_lt_mul hk'
    have ⟨e3, e4⟩ := eq_of_mul_add_eq hm hr e
    have hd := Nat.div_add_mod' k' R
    have hne : k' / R ≠ q := by
      intro e5
      rw [e5, e4] at hd
      lia
    have hgt : q < k' / R := by
      rcases Nat.lt_or_gt_of_ne hne with h1 | h1
      · have : (k' / R + 1) * R ≤ q * R := Nat.mul_le_mul_right R h1
        rw [Nat.succ_mul] at this
        lia
      · exact h1
    exact hlast _ (Nat.div_lt_of_lt_mul' hk') hgt e3

/-- An entry of a block that `scatterBlocks` does not write keeps its value. -/
theorem getElem_toArray_scatterBlocks_of_forall_ne (a : NDArray α) (C Q R : Nat)
    (hC : a.shape.size = C * R) (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) {c r : Nat} (hr : r < R)
    (hne : ∀ q (hq : q < Q), (blk q hq).1 ≠ c)
    (hx : c * R + r < (a.scatterBlocks C Q R hC blk val).toArray.size) :
    (a.scatterBlocks C Q R hC blk val).toArray[c * R + r] =
      a.toArray[c * R + r]'(by simpa using hx) := by
  rw [_root_.getElem_congr_coll (toArray_scatterBlocks ..)]
  apply Nat.getElem_fold_setIfInBounds_of_forall_ne
  intro k hk e
  exact hne _ _ (eq_of_mul_add_eq (Nat.mod_lt_of_lt_mul hk) hr e).1

/-- `scatterMask` writes the blocks of the subarrays at the positions `pos` of the true entries of a
mask. -/
theorem scatterMask_eq (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (pos : Array Nat)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size)
    (val : (k : Nat) → k < pos.size → (l : Nat) → l < Shape.size (a.shape.drop mask.ndim) → α) :
    a.scatterMask mask h pos hpos val = a.scatterBlocks mask.shape.size pos.size
      (Shape.size (a.shape.drop mask.ndim)) (mask_size_eq h) (fun k hk => ⟨pos[k], hpos k hk⟩) val := by
  rfl

/-- `scatterAxis` writes the blocks of the positions of `ind` along `axis`, for each position of the
axes before `axis`. -/
theorem scatterAxis_eq (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0))
    (val : (q : Nat) → q < Shape.size (a.shape.take axis) * ind.shape.size → (l : Nat) →
      l < Shape.size (a.shape.drop (axis + 1)) → α) :
    a.scatterAxis ind axis hax h val = a.scatterBlocks
      (Shape.size (a.shape.take axis) * a.shape.getD axis 0) (Shape.size (a.shape.take axis) * ind.shape.size)
      (Shape.size (a.shape.drop (axis + 1))) (indexArray_size_eq hax)
      (fun q hq => ⟨q / ind.shape.size * a.shape.getD axis 0 + wrapIndex (a.shape.getD axis 0)
        (ind.toArray[q % ind.shape.size]'(by rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)), by
          have h1 := Nat.div_lt_of_lt_mul' hq
          have h2 := IndicesIn.wrapIndex_lt_toArray h (i := q % ind.shape.size) (by
            rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)
          exact Nat.mul_add_lt_mul_of_lt_of_lt' h1 h2⟩) val := by
  rfl

/-! #### Boolean masks -/

/-- The positions of the true entries of a mask are increasing. -/
theorem maskPositions_lt_of_lt (mask : NDArray Bool) {i j : Nat} (hi : i < (maskPositions mask).size)
    (hj : j < (maskPositions mask).size) (hij : i < j) :
    (maskPositions mask)[i] < (maskPositions mask)[j] := by
  have hp := pairwise_nonzeroIndicesBy id mask
  rw [nonzeroIndicesBy_eq_maskPositions, List.pairwise_map] at hp
  have hp' : (maskPositions mask).toList.Pairwise (· < ·) := by
    refine hp.imp_of_mem fun {x y} hx hy hxy => ?_
    obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.1 hy
    simp only [Array.length_toList] at hi' hj'
    simp only [Array.getElem_toList] at hxy ⊢
    rwa [flatIndex_unflattenIndex (maskPositions_lt mask _ hi'),
      flatIndex_unflattenIndex (maskPositions_lt mask _ hj')] at hxy
  have := List.pairwise_iff_getElem.1 hp' i j (by simpa using hi) (by simpa using hj) hij
  simpa using this

/-- The mask is true at the positions of its true entries. -/
theorem getElem_toArray_maskPositions (mask : NDArray Bool) {k : Nat}
    (hk : k < (maskPositions mask).size) :
    mask.toArray[(maskPositions mask)[k]]'(by rw [size_toArray]; exact maskPositions_lt mask k hk) =
      true := by
  have hmem : (maskPositions mask)[k] ∈ (maskPositions mask).toList := by simp
  rw [toList_maskPositions] at hmem
  simp only [List.mem_map, List.mem_filter] at hmem
  obtain ⟨⟨b, j⟩, ⟨hj, hb⟩, e⟩ := hmem
  obtain ⟨hjl, hjb⟩ := List.mem_zipIdx' hj
  simp only at e hb
  subst e
  simp only [NDArray.toList, Array.getElem_toList] at hjb
  rw [← hjb]
  exact hb

theorem mask_inBounds_append {a : NDArray α} {mask : NDArray Bool}
    (h : a.shape.take mask.ndim = mask.shape) {k : Nat} (hk : k < (nonzeroIndicesBy id mask).length)
    {r : List Nat} (hr : InBounds r (a.shape.drop mask.ndim)) :
    InBounds ((nonzeroIndicesBy id mask)[k] ++ r) a.shape := by
  obtain ⟨hin, -⟩ := (mem_nonzeroIndicesBy id mask).1 (List.getElem_mem (l := nonzeroIndicesBy id mask) hk)
  rw [← h] at hin
  rw [← List.take_append_drop mask.ndim a.shape]
  exact inBounds_append hin hr

theorem mask_take_inBounds {a : NDArray α} {mask : NDArray Bool}
    (h : a.shape.take mask.ndim = mask.shape) {i : List Nat} (hi : InBounds i a.shape) :
    InBounds (i.take mask.ndim) mask.shape := by
  have hl : (a.shape.take mask.ndim).length = mask.ndim := by rw [h]; rfl
  rw [← List.take_append_drop mask.ndim a.shape] at hi
  have := hi.take_of_append
  rwa [hl, h] at this

/-- The row-major position in `a` of the `k`-th subarray selected by a mask, followed by `r`. -/
theorem flatIndex_mask_append {a : NDArray α} {mask : NDArray Bool}
    (h : a.shape.take mask.ndim = mask.shape) {k : Nat} (hk : k < (maskPositions mask).size)
    {r : List Nat} :
    flatIndex a.shape ((nonzeroIndicesBy id mask)[k]'(by rwa [← size_maskPositions]) ++ r) =
      (maskPositions mask)[k] * Shape.size (a.shape.drop mask.ndim) +
        flatIndex (a.shape.drop mask.ndim) r := by
  have hsplit : mask.shape ++ a.shape.drop mask.ndim = a.shape := by
    rw [← h, List.take_append_drop]
  have hidx : (nonzeroIndicesBy id mask)[k]'(by rwa [← size_maskPositions]) =
      unflattenIndex mask.shape (maskPositions mask)[k] := by
    simp only [nonzeroIndicesBy_eq_maskPositions, List.getElem_map, Array.getElem_toList]
  rw [hidx]
  conv => lhs; rw [← hsplit]
  rw [flatIndex_append (by simp), flatIndex_unflattenIndex (maskPositions_lt mask k hk)]

/-- The row-major position in `a` of `i`, split at the axes of a mask. -/
theorem flatIndex_mask_split {a : NDArray α} {mask : NDArray Bool}
    (h : a.shape.take mask.ndim = mask.shape) {i : List Nat} (hi : InBounds i a.shape) :
    flatIndex a.shape i = flatIndex mask.shape (i.take mask.ndim) * Shape.size (a.shape.drop mask.ndim) +
      flatIndex (a.shape.drop mask.ndim) (i.drop mask.ndim) := by
  have hsplit : mask.shape ++ a.shape.drop mask.ndim = a.shape := by
    rw [← h, List.take_append_drop]
  have hl : (i.take mask.ndim).length = mask.shape.length := by
    have := (mask_take_inBounds h hi).length_eq
    exact this
  conv => lhs; rw [← hsplit, ← List.take_append_drop mask.ndim i]
  rw [flatIndex_append hl]

@[simp] theorem shape_setMask (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (v : NDArray α)
    (hv : BroadcastsTo v.shape ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)) :
    (a.setMask mask h v hv).shape = a.shape := by
  rfl

@[simp] theorem shape_fillMask (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (x : α) : (a.fillMask mask h x).shape = a.shape := by
  rfl

/-- An entry of a subarray selected by the mask is the corresponding entry of the value: the entry at
`r` of the `k`-th selected subarray is the entry at `k :: r` of the broadcast value. -/
theorem getElem_setMask_of_mem (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (v : NDArray α)
    (hv : BroadcastsTo v.shape ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)) (k : Nat)
    (hk : k < (nonzeroIndicesBy id mask).length) (r : List Nat)
    (hr : InBounds r (a.shape.drop mask.ndim)) :
    (a.setMask mask h v hv)[(nonzeroIndicesBy id mask)[k] ++ r]'(by
        rw [shape_setMask]; exact mask_inBounds_append h hk hr) =
      v[broadcastIndex v.shape (k :: r)]'(inBounds_broadcastIndex (j := k :: r) hv
        (inBounds_cons_cons.2 ⟨hk, hr⟩)) := by
  have hk' : k < (maskPositions mask).size := by rwa [size_maskPositions]
  have hfr := flatIndex_lt hr
  rw [getElem_eq_toArray]
  simp only [shape_setMask]
  rw [_root_.getElem_congr_idx (flatIndex_mask_append h hk')]
  have hlast : ∀ q' (hq' : q' < (maskPositions mask).size), k < q' →
      (maskPositions mask)[q'] ≠ (maskPositions mask)[k] :=
    fun q' hq' hkq e => Nat.lt_irrefl _ (e ▸ maskPositions_lt_of_lt mask hk' hq' hkq)
  unfold setMask
  simp only [setMaskBy_eq_setMaskByImpl]
  unfold setMaskByImpl scatterMask
  split
  · rename_i h1
    refine (getElem_toArray_scatterBlocks_of_last _ _ _ _ _ _ _ hfr hk' rfl ?_ _).trans ?_
    · exact hlast
    · rw [getElem_of_size_eq_one h1]
      simp [NDArray.toArray]
  · refine (getElem_toArray_scatterBlocks_of_last _ _ _ _ _ _ _ hfr hk' rfl ?_ _).trans ?_
    · exact hlast
    simp only [Storage.get_eq']
    have hkr : InBounds (k :: r) ((maskPositions mask).size :: a.shape.drop mask.ndim) :=
      inBounds_cons_cons.2 ⟨hk', hr⟩
    rw [← getElem_broadcastIfNeeded v ((maskPositions mask).size :: a.shape.drop mask.ndim)
      (by rwa [size_maskPositions]) (k :: r) (by simpa using hkr), getElem_eq_toArray]
    simp only [shape_broadcastIfNeeded]
    rfl

/-- An entry outside the subarrays selected by the mask is unchanged. -/
theorem getElem_setMask_of_not_mem (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (v : NDArray α)
    (hv : BroadcastsTo v.shape ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim))
    (i : List Nat) (hi : InBounds i (a.setMask mask h v hv).shape)
    (hm : mask[i.take mask.ndim]'(mask_take_inBounds h (by simpa using hi)) = false) :
    (a.setMask mask h v hv)[i] = a[i]'(by simpa using hi) := by
  have hi' : InBounds i a.shape := by simpa using hi
  have hl := flatIndex_lt (hi'.drop mask.ndim)
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [shape_setMask]
  rw [_root_.getElem_congr_idx (flatIndex_mask_split h hi'),
    _root_.getElem_congr_idx (c := a.toArray) (flatIndex_mask_split h hi')]
  have hne : ∀ q (hq : q < (maskPositions mask).size),
      (maskPositions mask)[q] ≠ flatIndex mask.shape (i.take mask.ndim) := by
    intro q hq e
    have ht := getElem_toArray_maskPositions mask hq
    rw [getElem_eq_toArray] at hm
    simp only [e] at ht
    rw [ht] at hm
    cases hm
  unfold setMask
  simp only [setMaskBy_eq_setMaskByImpl]
  unfold setMaskByImpl scatterMask
  split <;> exact getElem_toArray_scatterBlocks_of_forall_ne _ _ _ _ _ _ _ hl hne _

/-- `fillMask` writes the scalar block by block, at the positions of the true entries of the mask. -/
private theorem fillMask_eq_scatterMask (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (x : α) :
    a.fillMask mask h x =
      a.scatterMask mask h (maskPositions mask) (maskPositions_lt mask) fun _ _ _ _ => x := by
  unfold scatterMask
  exact scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (size_cons ..)
    (fun q hq l hl => flatIndex_maskTarget h (maskPositions_lt mask) hq hl) fun _ _ _ _ _ => rfl

/-- An entry of a subarray selected by the mask is the scalar. -/
theorem getElem_fillMask_of_mem (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (x : α) (k : Nat)
    (hk : k < (nonzeroIndicesBy id mask).length) (r : List Nat)
    (hr : InBounds r (a.shape.drop mask.ndim)) :
    (a.fillMask mask h x)[(nonzeroIndicesBy id mask)[k] ++ r]'(by
        rw [shape_fillMask]; exact mask_inBounds_append h hk hr) = x := by
  have hk' : k < (maskPositions mask).size := by rwa [size_maskPositions]
  have hfr := flatIndex_lt hr
  rw [getElem_eq_toArray]
  simp only [shape_fillMask]
  rw [_root_.getElem_congr_idx (flatIndex_mask_append h hk')]
  simp only [fillMask_eq_scatterMask]
  unfold scatterMask
  refine getElem_toArray_scatterBlocks_of_last _ _ _ _ _ _ _ hfr hk' rfl ?_ _
  intro q' hq' hkq e
  have := maskPositions_lt_of_lt mask hk' hq' hkq
  simp only at e
  lia

/-- An entry outside the subarrays selected by the mask is unchanged. -/
theorem getElem_fillMask_of_not_mem (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (x : α) (i : List Nat)
    (hi : InBounds i (a.fillMask mask h x).shape)
    (hm : mask[i.take mask.ndim]'(mask_take_inBounds h (by simpa using hi)) = false) :
    (a.fillMask mask h x)[i] = a[i]'(by simpa using hi) := by
  have hi' : InBounds i a.shape := by simpa using hi
  have hl := flatIndex_lt (hi'.drop mask.ndim)
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [shape_fillMask]
  rw [_root_.getElem_congr_idx (flatIndex_mask_split h hi'),
    _root_.getElem_congr_idx (c := a.toArray) (flatIndex_mask_split h hi')]
  simp only [fillMask_eq_scatterMask]
  unfold scatterMask
  refine getElem_toArray_scatterBlocks_of_forall_ne _ _ _ _ _ _ _ hl ?_ _
  intro q hq e
  simp only at e
  have ht := getElem_toArray_maskPositions mask hq
  rw [getElem_eq_toArray] at hm
  simp only [e] at ht
  rw [ht] at hm
  cases hm

/-- `setMask?` succeeds for a mask with the shape of `a` and a 0- or 1-dimensional value that
broadcasts to the number of true entries. -/
theorem setMask?_eq_of_ndim_eq {a : NDArray α} {mask : NDArray Bool} {v : NDArray α}
    (h : a.shape.take mask.ndim = mask.shape) (hnd : mask.ndim = a.ndim) (hv1 : v.ndim ≤ 1)
    (hv : BroadcastsTo v.shape ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)) :
    a.setMask? mask v = .ok (a.setMask mask h v hv) := by
  unfold setMask?
  split
  · dsimp only
    split
    · split
      · rfl
      · rename_i hn
        exact absurd ⟨hv1, by rwa [size_maskPositions]⟩ hn
    · rename_i hn
      exact absurd hnd hn
  · rename_i h'
    exact absurd h h'

/-- `setMask?` succeeds for a mask with the shape of leading axes of `a`, but fewer axes, and a value
that broadcasts to the shape of `a[mask]` after NumPy's reshaping. -/
theorem setMask?_eq {a : NDArray α} {mask : NDArray Bool} {v : NDArray α} {s : Shape}
    (h : a.shape.take mask.ndim = mask.shape) (hnd : mask.ndim ≠ a.ndim)
    (hs : fancyShape? v.shape ((a.shape.drop mask.ndim).length + 1) = some s)
    (hv : BroadcastsTo s ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)) :
    a.setMask? mask v = .ok (a.setMask mask h (v.reshape s (size_fancyShape? hs))
      (by rw [shape_reshape]; exact hv)) := by
  unfold setMask?
  split
  · dsimp only
    split
    · rename_i hn
      exact absurd hn hnd
    · split
      · rename_i s' hs'
        have e : s' = s := by
          rw [List.length_cons] at hs'
          rw [hs] at hs'
          exact (Option.some.inj hs').symm
        subst e
        split
        · rfl
        · rename_i hn
          exact absurd (by rwa [size_maskPositions]) hn
      · rename_i hs'
        rw [List.length_cons, hs] at hs'
        cases hs'
  · rename_i h'
    exact absurd h h'

/-! #### Integer arrays along an axis -/

theorem _root_.Numeric.InBounds.take_take : {i : List Nat} → {s : Shape} → InBounds i s →
    (k : Nat) → InBounds (i.take k) (s.take k)
  | [], [], _, _ => by simp
  | _ :: _, _ :: _, _, 0 => by simp
  | _ :: _, _ :: _, h, k + 1 => ⟨h.1, Numeric.InBounds.take_take h.2 k⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem inBounds_takeShape {s t : Shape} {axis : Nat} {i m : List Nat} (hi : InBounds i s)
    (hm : InBounds m t) : InBounds (i.take axis ++ (m ++ i.drop (axis + 1))) (takeShape s t axis) :=
  inBounds_append (hi.take_take axis) (inBounds_append hm (hi.drop (axis + 1)))

/-- The row-major position of `i` in `s`, split at the axis `axis`. -/
theorem flatIndex_axis_split {s : Shape} {axis : Nat} (hax : axis < s.length) {i : List Nat}
    (hi : InBounds i s) :
    flatIndex s i = (flatIndex (s.take axis) (i.take axis) * s.getD axis 0 + i.getD axis 0) *
      Shape.size (s.drop (axis + 1)) + flatIndex (s.drop (axis + 1)) (i.drop (axis + 1)) := by
  have hl : axis < i.length := by rw [hi.length_eq]; exact hax
  have hs := List.take_append_getElem_cons_drop s hax
  have hi' := List.take_append_getElem_cons_drop i hl
  have hlen : (i.take axis).length = (s.take axis).length := by simp; lia
  conv => lhs; rw [← hs, ← hi']
  rw [flatIndex_append hlen, flatIndex_cons_cons, size_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem getD_lt_of_inBounds {s : Shape} {axis : Nat} (hax : axis < s.length) {i : List Nat}
    (hi : InBounds i s) : i.getD axis 0 < s.getD axis 0 := by
  have hl : axis < i.length := by rw [hi.length_eq]; exact hax
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax,
    List.getElem?_eq_getElem hl, Option.getD_some]
  exact hi.getElem_lt axis hl

@[simp] theorem shape_setIndexArray (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (v : NDArray α)
    (hv : BroadcastsTo v.shape (takeShape a.shape ind.shape axis)) :
    (a.setIndexArray ind axis hax h v hv).shape = a.shape := by
  rfl

@[simp] theorem shape_fillIndexArray (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (x : α) :
    (a.fillIndexArray ind axis hax h x).shape = a.shape := by
  rfl

/-- In the blocks of `scatterAxis`, the block of `i` is written last by the entry `m` of `ind`. -/
theorem scatterAxis_last {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) {i : List Nat} (hi : InBounds i a.shape) {m : List Nat}
    (hm : InBounds m ind.shape)
    (hlast : ∀ m' (hm' : InBounds m' ind.shape), flatIndex ind.shape m < flatIndex ind.shape m' →
      wrapIndex (a.shape.getD axis 0) ind[m'] ≠ i.getD axis 0)
    (q' : Nat) (hq' : q' < Shape.size (a.shape.take axis) * ind.shape.size)
    (hq : flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size + flatIndex ind.shape m < q')
    (e : q' / ind.shape.size * a.shape.getD axis 0 + wrapIndex (a.shape.getD axis 0)
        (ind.toArray[q' % ind.shape.size]'(by rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq')) =
      flatIndex (a.shape.take axis) (i.take axis) * a.shape.getD axis 0 + i.getD axis 0) : False := by
  have hax' : axis < a.shape.length := hax
  have hfm := flatIndex_lt hm
  have hw := IndicesIn.wrapIndex_lt_toArray h (i := q' % ind.shape.size) (by
    rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq')
  obtain ⟨e1, e2⟩ := eq_of_mul_add_eq hw (getD_lt_of_inBounds hax' hi) e
  have hmod := Nat.mod_lt_of_lt_mul hq'
  have hd := Nat.div_add_mod' q' ind.shape.size
  rw [e1] at hd
  have hgt : flatIndex ind.shape m < q' % ind.shape.size := by lia
  have hu := inBounds_unflattenIndex hmod
  refine hlast _ hu (by rw [flatIndex_unflattenIndex hmod]; exact hgt) ?_
  rw [getElem_eq_toArray]
  rw [← e2]
  congr 2
  exact flatIndex_unflattenIndex hmod

/-- An entry selected by the index array is the entry of the value for the last entry `m` of `ind`, in
row-major order, that designates its position along `axis`. -/
theorem getElem_setIndexArray_of_last (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (v : NDArray α)
    (hv : BroadcastsTo v.shape (takeShape a.shape ind.shape axis)) (i : List Nat)
    (hi : InBounds i (a.setIndexArray ind axis hax h v hv).shape) (m : List Nat)
    (hm : InBounds m ind.shape) (hx : wrapIndex (a.shape.getD axis 0) ind[m] = i.getD axis 0)
    (hlast : ∀ m' (hm' : InBounds m' ind.shape), flatIndex ind.shape m < flatIndex ind.shape m' →
      wrapIndex (a.shape.getD axis 0) ind[m'] ≠ i.getD axis 0) :
    (a.setIndexArray ind axis hax h v hv)[i] =
      v[broadcastIndex v.shape (i.take axis ++ (m ++ i.drop (axis + 1)))]'(inBounds_broadcastIndex hv
        (inBounds_takeShape (by simpa using hi) hm)) := by
  have hi' : InBounds i a.shape := by simpa using hi
  have hax' : axis < a.shape.length := hax
  have hp := flatIndex_lt (hi'.take_take axis)
  have hfm := flatIndex_lt hm
  have hfr := flatIndex_lt (hi'.drop (axis + 1))
  have hq : flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size + flatIndex ind.shape m <
      Shape.size (a.shape.take axis) * ind.shape.size := Nat.mul_add_lt_mul_of_lt_of_lt' hp hfm
  have e1 : (flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size + flatIndex ind.shape m) /
      ind.shape.size = flatIndex (a.shape.take axis) (i.take axis) := Nat.mul_add_div_of_lt hfm
  have e2 : (flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size + flatIndex ind.shape m) %
      ind.shape.size = flatIndex ind.shape m := Nat.mul_add_mod_of_lt hfm
  have hblk : (flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size + flatIndex ind.shape m) /
      ind.shape.size * a.shape.getD axis 0 + wrapIndex (a.shape.getD axis 0)
        (ind.toArray[(flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size +
          flatIndex ind.shape m) % ind.shape.size]'(by
            rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)) =
      flatIndex (a.shape.take axis) (i.take axis) * a.shape.getD axis 0 + i.getD axis 0 := by
    rw [← hx, getElem_eq_toArray]
    simp only [e1, e2]
  rw [getElem_eq_toArray]
  simp only [shape_setIndexArray]
  rw [_root_.getElem_congr_idx (flatIndex_axis_split hax' hi')]
  simp only [setIndexArray_eq_setIndexArrayImpl]
  unfold setIndexArrayImpl scatterAxis
  split
  · rename_i h1
    refine (getElem_toArray_scatterBlocks_of_last _ _ _ _ _ _ _ hfr hq hblk ?_ _).trans ?_
    · exact fun q' hq' hlt e => scatterAxis_last hax h hi' hm hlast q' hq' hlt e
    · rw [getElem_of_size_eq_one h1]
      simp [NDArray.toArray]
  · refine (getElem_toArray_scatterBlocks_of_last _ _ _ _ _ _ _ hfr hq hblk ?_ _).trans ?_
    · exact fun q' hq' hlt e => scatterAxis_last hax h hi' hm hlast q' hq' hlt e
    simp only [Storage.get_eq']
    have hj := inBounds_takeShape (axis := axis) hi' hm
    rw [← getElem_broadcastIfNeeded v (takeShape a.shape ind.shape axis) hv _ (by simpa using hj),
      getElem_eq_toArray]
    simp only [shape_broadcastIfNeeded]
    congr 1
    have hlen : (i.take axis).length = (a.shape.take axis).length := by
      simp [hi'.length_eq]
    rw [takeShape, flatIndex_append hlen, flatIndex_append hm.length_eq, size_append]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- An entry whose position along `axis` no entry of `ind` designates is unchanged. -/
theorem getElem_setIndexArray_of_forall_ne (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (v : NDArray α)
    (hv : BroadcastsTo v.shape (takeShape a.shape ind.shape axis)) (i : List Nat)
    (hi : InBounds i (a.setIndexArray ind axis hax h v hv).shape)
    (hne : ∀ m (hm : InBounds m ind.shape), wrapIndex (a.shape.getD axis 0) ind[m] ≠ i.getD axis 0) :
    (a.setIndexArray ind axis hax h v hv)[i] = a[i]'(by simpa using hi) := by
  have hi' : InBounds i a.shape := by simpa using hi
  have hax' : axis < a.shape.length := hax
  have hfr := flatIndex_lt (hi'.drop (axis + 1))
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [shape_setIndexArray]
  rw [_root_.getElem_congr_idx (flatIndex_axis_split hax' hi'),
    _root_.getElem_congr_idx (c := a.toArray) (flatIndex_axis_split hax' hi')]
  have hne' : ∀ q (hq : q < Shape.size (a.shape.take axis) * ind.shape.size),
      q / ind.shape.size * a.shape.getD axis 0 + wrapIndex (a.shape.getD axis 0)
        (ind.toArray[q % ind.shape.size]'(by rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)) ≠
      flatIndex (a.shape.take axis) (i.take axis) * a.shape.getD axis 0 + i.getD axis 0 := by
    intro q hq e
    have hmod := Nat.mod_lt_of_lt_mul hq
    have hw := IndicesIn.wrapIndex_lt_toArray h (i := q % ind.shape.size) (by
      rw [size_toArray]; exact hmod)
    have e2 := (eq_of_mul_add_eq hw (getD_lt_of_inBounds hax' hi') e).2
    refine hne _ (inBounds_unflattenIndex hmod) ?_
    rw [getElem_eq_toArray, ← e2]
    congr 2
    exact flatIndex_unflattenIndex hmod
  simp only [setIndexArray_eq_setIndexArrayImpl]
  unfold setIndexArrayImpl scatterAxis
  split <;> exact getElem_toArray_scatterBlocks_of_forall_ne _ _ _ _ _ _ _ hfr hne' _

/-- An entry selected by the index array is the scalar. -/
theorem getElem_fillIndexArray_of_mem (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (x : α) (i : List Nat)
    (hi : InBounds i (a.fillIndexArray ind axis hax h x).shape) (m : List Nat)
    (hm : InBounds m ind.shape) (hx : wrapIndex (a.shape.getD axis 0) ind[m] = i.getD axis 0) :
    (a.fillIndexArray ind axis hax h x)[i] = x := by
  have hi' : InBounds i a.shape := by simpa using hi
  have hax' : axis < a.shape.length := hax
  have hp := flatIndex_lt (hi'.take_take axis)
  have hfr := flatIndex_lt (hi'.drop (axis + 1))
  -- The last entry of `ind` that designates the position of `i`.
  -- Induction on the number of entries of `ind` after `m`, towards the last one that designates the
  -- position of `i`.
  have key : ∀ (k : Nat) (m : List Nat) (hm : InBounds m ind.shape),
      ind.shape.size - flatIndex ind.shape m ≤ k →
      wrapIndex (a.shape.getD axis 0) ind[m] = i.getD axis 0 →
      (a.fillIndexArray ind axis hax h x)[i]'hi = x := by
    intro k
    induction k with
    | zero =>
      intro m hm hk _
      have := flatIndex_lt hm
      lia
    | succ k ih =>
      intro m hm hk hx
      by_cases hl : ∀ m' (hm' : InBounds m' ind.shape), flatIndex ind.shape m < flatIndex ind.shape m' →
          wrapIndex (a.shape.getD axis 0) ind[m'] ≠ i.getD axis 0
      · have hfm := flatIndex_lt hm
        have hq : flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size + flatIndex ind.shape m <
            Shape.size (a.shape.take axis) * ind.shape.size := Nat.mul_add_lt_mul_of_lt_of_lt' hp hfm
        have e1 : (flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size +
            flatIndex ind.shape m) / ind.shape.size = flatIndex (a.shape.take axis) (i.take axis) :=
          Nat.mul_add_div_of_lt hfm
        have e2 : (flatIndex (a.shape.take axis) (i.take axis) * ind.shape.size +
            flatIndex ind.shape m) % ind.shape.size = flatIndex ind.shape m := Nat.mul_add_mod_of_lt hfm
        rw [getElem_eq_toArray]
        simp only [shape_fillIndexArray]
        rw [_root_.getElem_congr_idx (flatIndex_axis_split hax' hi')]
        simp only [fillIndexArray_eq_fillIndexArrayImpl]
        unfold fillIndexArrayImpl scatterAxis
        refine getElem_toArray_scatterBlocks_of_last _ _ _ _ _ _ _ hfr hq ?_ ?_ _
        · rw [← hx, getElem_eq_toArray]
          simp only [e1, e2]
        · exact fun q' hq' hlt e => scatterAxis_last hax h hi' hm hl q' hq' hlt e
      · simp only [Classical.not_forall, Classical.not_not] at hl
        obtain ⟨m', hm', hlt', hx'⟩ := hl
        have := flatIndex_lt hm'
        exact ih m' hm' (by lia) hx'
  exact key _ m hm (Nat.le_refl _) hx

/-- `fillIndexArray?` with an index array of at least one axis, an axis of `a` and valid indices is
`fillIndexArray`. -/
theorem fillIndexArray?_eq {a : NDArray α} {ind : NDArray Int} {axis : Nat} {x : α}
    (h0 : ind.shape ≠ []) (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) :
    a.fillIndexArray? ind axis x = .ok (a.fillIndexArray ind axis hax h x) := by
  unfold fillIndexArray?
  simp only [h0, hax, h, ↓reduceDIte]

/-- `setIndexArray?` with an index array of at least one axis, an axis of `a`, valid indices, and a
value whose shape `fancyShape?` turns into one that broadcasts to the selection, is `setIndexArray` of
the reshaped value. -/
theorem setIndexArray?_eq {a : NDArray α} {ind : NDArray Int} {axis : Nat} {v : NDArray α}
    {s : Shape} (h0 : ind.shape ≠ []) (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0))
    (hs : fancyShape? v.shape (takeShape a.shape ind.shape axis).length = some s)
    (hv : BroadcastsTo s (takeShape a.shape ind.shape axis)) :
    a.setIndexArray? ind axis v = .ok (a.setIndexArray ind axis hax h
      (v.reshape s (size_fancyShape? hs)) (by rw [shape_reshape]; exact hv)) := by
  unfold setIndexArray?
  simp only [h0, hax, h, ↓reduceDIte]
  split
  · rename_i s' hs'
    have e : s' = s := by rw [hs] at hs'; exact (Option.some.inj hs').symm
    subst e
    simp only [hv, ↓reduceDIte]
  · rename_i hs'
    rw [hs] at hs'
    cases hs'

/-- `fillMask?` succeeds for a mask with the shape of the leading axes of `a`. -/
theorem fillMask?_eq {a : NDArray α} {mask : NDArray Bool} {x : α}
    (h : a.shape.take mask.ndim = mask.shape) : a.fillMask? mask x = .ok (a.fillMask mask h x) := by
  unfold fillMask?
  split
  · rfl
  · rename_i h'
    exact absurd h h'

/-- An entry whose position along `axis` no entry of `ind` designates is unchanged. -/
theorem getElem_fillIndexArray_of_forall_ne (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (x : α) (i : List Nat)
    (hi : InBounds i (a.fillIndexArray ind axis hax h x).shape)
    (hne : ∀ m (hm : InBounds m ind.shape), wrapIndex (a.shape.getD axis 0) ind[m] ≠ i.getD axis 0) :
    (a.fillIndexArray ind axis hax h x)[i] = a[i]'(by simpa using hi) := by
  have hi' : InBounds i a.shape := by simpa using hi
  have hax' : axis < a.shape.length := hax
  have hfr := flatIndex_lt (hi'.drop (axis + 1))
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [shape_fillIndexArray]
  rw [_root_.getElem_congr_idx (flatIndex_axis_split hax' hi'),
    _root_.getElem_congr_idx (c := a.toArray) (flatIndex_axis_split hax' hi')]
  have hne' : ∀ q (hq : q < Shape.size (a.shape.take axis) * ind.shape.size),
      q / ind.shape.size * a.shape.getD axis 0 + wrapIndex (a.shape.getD axis 0)
        (ind.toArray[q % ind.shape.size]'(by rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)) ≠
      flatIndex (a.shape.take axis) (i.take axis) * a.shape.getD axis 0 + i.getD axis 0 := by
    intro q hq e
    have hmod := Nat.mod_lt_of_lt_mul hq
    have hw := IndicesIn.wrapIndex_lt_toArray h (i := q % ind.shape.size) (by
      rw [size_toArray]; exact hmod)
    have e2 := (eq_of_mul_add_eq hw (getD_lt_of_inBounds hax' hi') e).2
    refine hne _ (inBounds_unflattenIndex hmod) ?_
    rw [getElem_eq_toArray, ← e2]
    congr 2
    exact flatIndex_unflattenIndex hmod
  simp only [fillIndexArray_eq_fillIndexArrayImpl]
  unfold fillIndexArrayImpl scatterAxis
  exact getElem_toArray_scatterBlocks_of_forall_ne _ _ _ _ _ _ _ hfr hne' _

/-! ### When the operations succeed, and their `!` versions -/

/-- `take` without an axis takes from the flattened array. -/
theorem take?_none (a : NDArray α) (ind : NDArray Int) : a.take? ind none = a.flatten.take? ind (some 0) := by
  have h1 : a.flatten.ndim ≠ 0 := by simp [flatten, reshape, ndim]
  have h0 : normalizeAxis a.flatten.ndim 0 = some 0 := by
    simp [normalizeAxis, flatten, reshape, ndim]
  unfold take?
  simp only [h1, ↓reduceIte, h0]

/-- `take` of a 0-dimensional array takes from the flattened array. -/
theorem take?_of_ndim_eq_zero {a : NDArray α} (hnd : a.ndim = 0) (ind : NDArray Int) (ax : Int) :
    a.take? ind (some ax) = a.flatten.take? ind (some ax) := by
  have h1 : a.flatten.ndim ≠ 0 := by simp [flatten, reshape, ndim]
  have h2 : a.flatten.ndim = 1 := by simp [flatten, reshape, ndim]
  unfold take?
  simp only [hnd, h2, ↓reduceIte, Nat.one_ne_zero]

/-- `take` along an axis of an array with axes: `take` for valid indices, an empty array when an axis
before `axis` has length `0` (NumPy then does not check the indices), and `none` otherwise. -/
theorem take?_eq_dite {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) :
    a.take? ind (some ax) =
      if h : IndicesIn ind (a.shape.getD k 0) then some (a.take ind k (normalizeAxis_lt hk) h)
      else if hz : Shape.size (a.shape.take k) = 0 then
        some (emptyWithShape (takeShape a.shape ind.shape k) (by
          simp only [takeShape, Shape.size_append, hz, Nat.zero_mul]))
      else none := by
  simp only [take?, hnd, ↓reduceIte, hk, normalizeAxis_lt hk, ↓reduceDIte]

/-- `take` along an axis of an array with axes succeeds exactly when the indices are valid or an
axis before `axis` has length `0`. -/
theorem isSome_take?_iff {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) :
    (a.take? ind (some ax)).isSome ↔
      IndicesIn ind (a.shape.getD k 0) ∨ Shape.size (a.shape.take k) = 0 := by
  rw [take?_eq_dite hnd hk]
  by_cases h : IndicesIn ind (a.shape.getD k 0)
  · simp only [h, ↓reduceDIte, Option.isSome_some, true_or]
  · by_cases hz : Shape.size (a.shape.take k) = 0
    · simp only [h, hz, ↓reduceDIte, Option.isSome_some, or_true]
    · simp only [h, hz, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, or_self]

/-- The shape of `take` along an axis: the axes of `a` before `axis`, those of the indices, then
those of `a` after `axis`. -/
theorem shape_of_take? {a r : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (h : a.take? ind (some ax) = some r) :
    r.shape = takeShape a.shape ind.shape k := by
  rw [take?_eq_dite hnd hk] at h
  split at h
  · cases h; rw [shape_take]
  · split at h
    · cases h; simp [emptyWithShape]
    · cases h

theorem indicesIn_of_take? {a r : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat}
    (hnd : a.ndim ≠ 0) (hk : normalizeAxis a.ndim ax = some k) (h : a.take? ind (some ax) = some r)
    {j : List Nat} (hj : InBounds j r.shape) : IndicesIn ind (a.shape.getD k 0) := by
  have hs := shape_of_take? hnd hk h
  rw [take?_eq_dite hnd hk] at h
  split at h
  · assumption
  · split at h
    · rename_i hz
      exfalso
      have := flatIndex_lt hj
      rw [hs, takeShape, Shape.size_append, hz] at this
      lia
    · cases h

/-- The entries of `take` along an axis: the entry at `j` is the entry of `a` with the coordinates of
the indices replaced by the index they designate (counted from the end when negative). -/
theorem getElem_of_take? {a r : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat}
    (hnd : a.ndim ≠ 0) (hk : normalizeAxis a.ndim ax = some k) (h : a.take? ind (some ax) = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = a[j.take k ++ wrapIndex (a.shape.getD k 0)
          (ind[(j.drop k).take ind.ndim]'(takeShape_parts (normalizeAxis_lt hk)
            (by rwa [shape_of_take? hnd hk h] at hj)).2.1) :: j.drop (k + ind.ndim)]'(
        take_inBounds (normalizeAxis_lt hk) (indicesIn_of_take? hnd hk h hj)
          (by rwa [shape_of_take? hnd hk h] at hj) _) := by
  have hin := indicesIn_of_take? hnd hk h hj
  rw [take?_eq hnd hk hin, Option.some.injEq] at h
  subst h
  rw [getElem_take]

/-- `take!` is `take?` when it succeeds. -/
theorem take!_eq {a r : NDArray α} {ind : NDArray Int} {axis : Option Int}
    (h : a.take? ind axis = some r) : a.take! ind axis = r := by
  unfold take!; rw [h]; rfl

/-- Integer-array indexing along one axis succeeds exactly when the axis is an axis of `a` and every
index is valid. -/
theorem isSome_indexArray?_iff {a : NDArray α} {ind : NDArray Int} {axis : Nat} :
    (a.indexArray? ind axis).isSome ↔ ∃ _ : axis < a.ndim, IndicesIn ind (a.shape.getD axis 0) := by
  unfold indexArray?
  by_cases hk : axis < a.ndim
  · by_cases h : IndicesIn ind (a.shape.getD axis 0)
    · simp only [hk, h, ↓reduceDIte, Option.isSome_some, exists_const]
    · simp only [hk, h, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, exists_const]
  · simp [hk]

/-- `take_along_axis` without an axis works on the flattened array, with 1-dimensional indices. -/
theorem takeAlongAxis?_none (a : NDArray α) (ind : NDArray Int) :
    a.takeAlongAxis? ind none = if ind.ndim = 1 then a.flatten.takeAlongAxis? ind (some 0) else none := by
  have h2 : a.flatten.ndim = 1 := by simp [flatten, reshape, ndim]
  have h0 : normalizeAxis 1 0 = some 0 := by simp [normalizeAxis]
  unfold takeAlongAxis?
  by_cases h : ind.ndim = 1
  · simp only [h, ↓reduceIte, h2, h0, Option.map_some]
  · simp only [h, ↓reduceIte]

/-- `take_along_axis` fails on arrays with different numbers of axes. -/
theorem takeAlongAxis?_eq_none_of_ndim {a : NDArray α} {ind : NDArray Int} (hnd : a.ndim ≠ ind.ndim)
    (ax : Int) : a.takeAlongAxis? ind (some ax) = none := by
  simp only [takeAlongAxis?, hnd, ↓reduceIte]

/-- `take_along_axis` along an axis: `takeAlongAxis` for shapes that broadcast and valid indices, an
empty array when the result has no entries (NumPy then does not check the indices), and `none`
otherwise. -/
theorem takeAlongAxis?_eq_dite {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} {r : Shape}
    (hnd : a.ndim = ind.ndim) (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = some r) :
    a.takeAlongAxis? ind (some ax) =
      if h : IndicesIn ind (a.shape.getD k 0) then
        some (a.takeAlongAxis ind k r (broadcastCombine_spec hr).1 (broadcastCombine_spec hr).2
          (normalizeAxis_lt hk) h)
      else if hz : Shape.size (r.set k (ind.shape.getD k 0)) = 0 then some (emptyWithShape _ hz)
      else none := by
  have hlt : k < a.ndim := normalizeAxis_lt hk
  simp only [takeAlongAxis?, eq_true hnd, ↓reduceIte, hk, Option.map_some, hlt, ↓reduceDIte]
  split
  · rename_i h'; rw [hr] at h'; cases h'
  · rename_i r' h'
    rw [hr] at h'
    cases h'
    rfl

/-- `take_along_axis` fails on shapes that do not broadcast together outside the axis. -/
theorem takeAlongAxis?_eq_none_of_broadcast {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = none) :
    a.takeAlongAxis? ind (some ax) = none := by
  by_cases hnd : a.ndim = ind.ndim
  · have hlt : k < a.ndim := normalizeAxis_lt hk
    simp only [takeAlongAxis?, eq_true hnd, ↓reduceIte, hk, Option.map_some, hlt, ↓reduceDIte]
    split
    · rfl
    · rename_i r' h'; rw [hr] at h'; cases h'
  · exact takeAlongAxis?_eq_none_of_ndim hnd ax

/-- `take_along_axis` along an axis succeeds, for shapes that broadcast together outside the axis,
exactly when the indices are valid or the result has no entries. -/
theorem isSome_takeAlongAxis?_iff {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} {r : Shape}
    (hnd : a.ndim = ind.ndim) (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = some r) :
    (a.takeAlongAxis? ind (some ax)).isSome ↔
      IndicesIn ind (a.shape.getD k 0) ∨ Shape.size (r.set k (ind.shape.getD k 0)) = 0 := by
  rw [takeAlongAxis?_eq_dite hnd hk hr]
  by_cases h : IndicesIn ind (a.shape.getD k 0)
  · simp only [h, ↓reduceDIte, Option.isSome_some, true_or]
  · by_cases hz : Shape.size (r.set k (ind.shape.getD k 0)) = 0
    · simp only [h, hz, ↓reduceDIte, Option.isSome_some, or_true]
    · simp only [h, hz, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, or_self]

/-- The shape of `take_along_axis`: the broadcast shape of `a` and the indices outside the axis, with
the length of the indices along it. -/
theorem shape_of_takeAlongAxis? {a b : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} {r : Shape}
    (hnd : a.ndim = ind.ndim) (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = some r)
    (h : a.takeAlongAxis? ind (some ax) = some b) : b.shape = r.set k (ind.shape.getD k 0) := by
  rw [takeAlongAxis?_eq_dite hnd hk hr] at h
  split at h
  · cases h; rw [shape_takeAlongAxis]
  · split at h
    · cases h; simp [emptyWithShape]
    · cases h

theorem indicesIn_of_takeAlongAxis? {a b : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat}
    {r : Shape} (hnd : a.ndim = ind.ndim) (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = some r)
    (h : a.takeAlongAxis? ind (some ax) = some b) {j : List Nat} (hj : InBounds j b.shape) :
    IndicesIn ind (a.shape.getD k 0) := by
  have hs := shape_of_takeAlongAxis? hnd hk hr h
  rw [takeAlongAxis?_eq_dite hnd hk hr] at h
  split at h
  · assumption
  · split at h
    · rename_i hz
      exfalso
      have := flatIndex_lt hj
      rw [hs, hz] at this
      lia
    · cases h

/-- The entries of `take_along_axis`: the entry at `j` is the entry of `a` at `j`, broadcast, with
its coordinate along the axis replaced by the entry of the indices at `j`, broadcast (counted from
the end when negative). -/
theorem getElem_of_takeAlongAxis? {a b : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat}
    {r : Shape} (hnd : a.ndim = ind.ndim) (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = some r)
    (h : a.takeAlongAxis? ind (some ax) = some b) (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = a[(broadcastIndexAux (a.shape.set k 1) (j.set k 0)).set k
        (wrapIndex (a.shape.getD k 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind
          (broadcastCombine_spec hr).2 (takeAlongAxis_axis_lt (broadcastCombine_spec hr).1
            (broadcastCombine_spec hr).2 (normalizeAxis_lt hk))
          (by rwa [shape_of_takeAlongAxis? hnd hk hr h] at hj))))]'(
        takeAlongAxis_inBounds (broadcastCombine_spec hr).1 (broadcastCombine_spec hr).2
          (normalizeAxis_lt hk) (indicesIn_of_takeAlongAxis? hnd hk hr h hj)
          (by rwa [shape_of_takeAlongAxis? hnd hk hr h] at hj)) := by
  have hin := indicesIn_of_takeAlongAxis? hnd hk hr h hj
  rw [takeAlongAxis?_eq hnd hk hr hin, Option.some.injEq] at h
  subst h
  rw [getElem_takeAlongAxis]

/-- `takeAlongAxis!` is `takeAlongAxis?` when it succeeds. -/
theorem takeAlongAxis!_eq {a r : NDArray α} {ind : NDArray Int} {axis : Option Int}
    (h : a.takeAlongAxis? ind axis = some r) : a.takeAlongAxis! ind axis = r := by
  unfold takeAlongAxis!; rw [h]; rfl

theorem size_eq_zero_of_zero_mem : {m : Shape} → 0 ∈ m → Shape.size m = 0
  | [], h => by simp at h
  | k :: m, h => by
    rw [Shape.size_cons]
    rcases List.mem_cons.1 h with h | h
    · rw [← h, Nat.zero_mul]
    · rw [size_eq_zero_of_zero_mem h, Nat.mul_zero]

theorem take_eq_of_zip_all {s m : Shape} (hl : m.length ≤ s.length)
    (h : (List.zip (s.take m.length) m).all (fun (n, k) => n == k || k == 0) = true)
    (hne : ∀ k ∈ m, k ≠ 0) : s.take m.length = m := by
  induction m generalizing s with
  | nil => simp
  | cons k m ih =>
    cases s with
    | nil => simp at hl
    | cons n s =>
      simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      simp only [List.length_cons, List.take_succ_cons, List.cons.injEq]
      have hk := hne k (by simp)
      refine ⟨by rcases h.1 with h1 | h1 <;> simp_all, ih (by simp at hl; lia) h.2 ?_⟩
      intro x hx; exact hne x (by simp [hx])

/-- A mask compatible with `a` that does not have the shape of the leading axes of `a` has an axis of
length `0`, hence no entry. -/
theorem size_eq_zero_of_maskCompatible {s m : Shape} (hc : maskCompatible s m = true)
    (hne : s.take m.length ≠ m) : Shape.size m = 0 := by
  simp only [maskCompatible, Bool.and_eq_true, decide_eq_true_eq] at hc
  have : ∃ k ∈ m, k = 0 := by
    refine Classical.byContradiction fun hk => hne (take_eq_of_zip_all hc.1 hc.2 ?_)
    intro k hkm hk0
    exact hk ⟨k, hkm, hk0⟩
  obtain ⟨k, hkm, rfl⟩ := this
  exact size_eq_zero_of_zero_mem hkm

theorem length_nonzeroIndicesBy_of_size_eq_zero {mask : NDArray Bool} (h : mask.shape.size = 0) :
    (nonzeroIndicesBy id mask).length = 0 := by
  rw [← size_maskPositions]
  rcases Nat.eq_zero_or_pos (maskPositions mask).size with h0 | hpos
  · exact h0
  · have := maskPositions_lt mask 0 hpos
    lia

/-- Boolean-mask indexing succeeds exactly when the mask is compatible with the leading axes of `a`
(`maskCompatible`: each axis of the mask has the length of the axis of `a`, or length `0`). -/
theorem isSome_maskIndex?_iff {a : NDArray α} {mask : NDArray Bool} :
    (a.maskIndex? mask).isSome ↔ maskCompatible a.shape mask.shape = true := by
  unfold maskIndex?
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff, maskCompatible, Bool.and_eq_true, decide_eq_true_eq]
    have hl : mask.shape.length ≤ a.shape.length := by
      have := congrArg List.length h; simp [ndim] at this; lia
    refine ⟨hl, ?_⟩
    rw [show mask.shape.length = mask.ndim from rfl, h]
    exact List.all_zip_self_beq_or_beq_zero _
  · split
    · rename_i hc
      simp only [Option.isSome_some, true_iff, maskCompatible, Bool.and_eq_true, decide_eq_true_eq]
      exact hc
    · rename_i hc
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, maskCompatible,
        Bool.and_eq_true, decide_eq_true_eq]
      exact hc

/-- The shape of `a[mask]`: one row per true entry of the mask, then the axes of `a` after those of
the mask. -/
theorem shape_of_maskIndex? {a r : NDArray α} {mask : NDArray Bool}
    (h : a.maskIndex? mask = some r) :
    r.shape = (nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim := by
  unfold maskIndex? at h
  split at h
  · cases h; rw [shape_maskIndex]
  · rename_i hne
    split at h
    · rename_i hc
      cases h
      have hz := size_eq_zero_of_maskCompatible (s := a.shape) (m := mask.shape) (by
        simp only [maskCompatible, Bool.and_eq_true, decide_eq_true_eq]; exact hc) hne
      simp [emptyWithShape, length_nonzeroIndicesBy_of_size_eq_zero hz]
    · cases h

theorem maskIndex?_shape_eq {a r : NDArray α} {mask : NDArray Bool}
    (h : a.maskIndex? mask = some r) {j : List Nat} (hj : InBounds j r.shape) :
    a.shape.take mask.ndim = mask.shape := by
  unfold maskIndex? at h
  split at h
  · assumption
  · split at h
    · cases h
      match j, hj with
      | _ :: _, hj => simp [emptyWithShape] at hj
    · cases h

/-- The entries of `a[mask]`: the entry at `k :: rest` is the entry of `a` at the `k`-th true
position of the mask (in row-major order), followed by `rest`. -/
theorem getElem_of_maskIndex? {a r : NDArray α} {mask : NDArray Bool}
    (h : a.maskIndex? mask = some r) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = a[(nonzeroIndicesBy id mask)[j.headD 0]'(by
          rw [shape_of_maskIndex? h] at hj
          match j, hj with
          | _ :: _, hj => exact hj.1) ++ j.tail]'(
        maskIndex_inBounds (maskIndex?_shape_eq h hj) (by rwa [shape_of_maskIndex? h] at hj)) := by
  have hs := maskIndex?_shape_eq h hj
  rw [maskIndex?_eq hs, Option.some.injEq] at h
  subst h
  rw [getElem_maskIndex]

/-- `maskIndex!` is `maskIndex?` when it succeeds. -/
theorem maskIndex!_eq {a r : NDArray α} {mask : NDArray Bool} (h : a.maskIndex? mask = some r) :
    a.maskIndex! mask = r := by
  unfold maskIndex!; rw [h]; rfl

/-- `setMask!` is `setMask?` when it succeeds. -/
theorem setMask!_eq {a b v : NDArray α} {mask : NDArray Bool} (h : a.setMask? mask v = .ok b) :
    a.setMask! mask v = b := by
  unfold setMask!; rw [h]

/-- `fillMask!` is `fillMask?` when it succeeds. -/
theorem fillMask!_eq {a b : NDArray α} {mask : NDArray Bool} {x : α} (h : a.fillMask? mask x = .ok b) :
    a.fillMask! mask x = b := by
  unfold fillMask!; rw [h]

/-- `setIndexArray!` is `setIndexArray?` when it succeeds. -/
theorem setIndexArray!_eq {a b v : NDArray α} {ind : NDArray Int} {axis : Nat}
    (h : a.setIndexArray? ind axis v = .ok b) : a.setIndexArray! ind axis v = b := by
  unfold setIndexArray!; rw [h]

/-- `fillIndexArray!` is `fillIndexArray?` when it succeeds. -/
theorem fillIndexArray!_eq {a b : NDArray α} {ind : NDArray Int} {axis : Nat} {x : α}
    (h : a.fillIndexArray? ind axis x = .ok b) : a.fillIndexArray! ind axis x = b := by
  unfold fillIndexArray!; rw [h]

/-- A mask with an axis of length `0` that does not match `a` selects nothing: `a[mask] = x` leaves
`a` unchanged. -/
theorem fillMask?_eq_of_compatible {a : NDArray α} {mask : NDArray Bool} {x : α}
    (h : a.shape.take mask.ndim ≠ mask.shape) (hc : maskCompatible a.shape mask.shape = true) :
    a.fillMask? mask x = .ok a := by
  unfold fillMask?
  simp only [h, ↓reduceDIte, hc, ↓reduceIte]

end NDArray

end Numeric
