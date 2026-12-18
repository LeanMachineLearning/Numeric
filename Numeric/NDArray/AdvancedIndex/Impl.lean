/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.AdvancedIndex.Defs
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
# The code of advanced indexing

The twins of the specifications of `Numeric.NDArray.AdvancedIndex`, which the `@[csimp]` theorems
there substitute in compiled code, and the buffer kernels they use:

* `allInImpl` checks the bounds of the entries in one loop, and `maskPositionsImpl` collects the
  positions of the true entries of a mask in one loop;
* `takeImpl` (with `takeBy`), `takeAlongAxisImpl` (with `takeAlongSame` when nothing is broadcast)
  and `maskIndexImpl` (with `maskIndexBy`) copy contiguous blocks;
* `setMaskByImpl`, `fillMaskImpl`, `setIndexArrayImpl` and `fillIndexArrayImpl` write block by block
  (`scatterMask` and `scatterAxis`, both `scatterBlocks`), in place when the buffer of the array is
  not shared.
-/

public section

universe u v

namespace Numeric

open Shape

/-- `allIn`, in one loop over the entries. -/
def allInImpl (xs : Array Int) (lo hi : Int) : Bool :=
  ufold xs.size (fun i h acc => acc && (decide (lo ≤ xs[i]) && decide (xs[i] < hi))) true

namespace NDArray

variable {α : Type u} [Storage α]

theorem IndicesIn.wrapIndex_lt_toArray {ind : NDArray Int} {n : Nat} (h : IndicesIn ind n) {i : Nat}
    (hi : i < ind.toArray.size) : wrapIndex n ind.toArray[i] < n := by
  have hmem : ind.toArray[i] ∈ ind.toList := by simp [NDArray.toList]
  exact Numeric.wrapIndex_lt (h _ hmem).1 (h _ hmem).2

/-- `take` along an axis of length `n`. -/
def takeBy (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.shape.length) (n : Nat)
    (hn : n = a.shape[axis]) (h : IndicesIn ind n) : NDArray α :=
  a.gatherAxis axis hax ind.shape (takeShape a.shape ind.shape axis) rfl fun i hi =>
    ⟨wrapIndex n (ind.toArray[i]'(by rw [size_toArray]; exact hi)), by
      rw [← hn]; exact IndicesIn.wrapIndex_lt_toArray h _⟩

/-- `take`, with each output row of the axes after `axis` copied as a contiguous block. -/
def takeImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  a.takeBy ind axis hax (a.shape.getD axis 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some]) h

/-- The buffer of `takeAlongSame`: the source `src` is read as `P` slabs of `N * B` entries, the
indices `ind` and the result as `P` slabs of `M * B` entries. Entry `(p * M + i) * B + b` of the
result is the entry of `src` at `p * (N * B) + x * B + b`, where `x` is entry `(p * M + i) * B + b`
of `ind`, wrapped. The slab base and the row start are computed once per slab and per row. -/
@[inline] def takeAlongBuf (src : Storage.Buf α) (ind : Array Int) (P M B N : Nat)
    (hind : ind.size = P * (M * B)) (hsrc : P * (N * B) ≤ Storage.size src)
    (hw : ∀ k (hk : k < ind.size), wrapIndex N ind[k] < N) : Storage.Buf α :=
  if hB : B = 1 then
    -- Rows of single entries: two loops instead of three.
    ufold P (fun p hp acc =>
      let base := p * N
      let k0 := p * M
      ufold M (fun i hi acc =>
        Storage.push acc (Storage.get src
          (base + wrapIndex N (ind[k0 + i]'(by
            rw [hind, hB]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this)))
          (by
            have := Nat.mul_mul_add_mul_add_lt_mul_mul (B := 1) hp (hw (p * M + i) (by
              rw [hind, hB]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this))
              Nat.one_pos
            subst hB
            simp only [Nat.mul_one, Nat.add_zero] at this hsrc
            exact Nat.lt_of_lt_of_le this hsrc))) acc)
      (Storage.empty (P * (M * B)))
  else
  ufold P (fun p hp acc =>
    let base := p * (N * B)
    ufold M (fun i hi acc =>
      let k0 := (p * M + i) * B
      ufold B (fun b hb acc =>
        Storage.push acc (Storage.get src
          (base + wrapIndex N (ind[k0 + b]'(by rw [hind]; exact Nat.mul_add_mul_add_lt_mul_mul' hp hi hb)) * B + b)
          (Nat.lt_of_lt_of_le (Nat.mul_mul_add_mul_add_lt_mul_mul hp (hw _ _) hb) hsrc))) acc) acc)
    (Storage.empty (P * (M * B)))

theorem toArray_takeAlongBuf (src : Storage.Buf α) (ind : Array Int) (P M B N : Nat)
    (hind : ind.size = P * (M * B)) (hsrc : P * (N * B) ≤ Storage.size src)
    (hw : ∀ k (hk : k < ind.size), wrapIndex N ind[k] < N) :
    Storage.toArray (takeAlongBuf src ind P M B N hind hsrc hw) =
      Array.ofFn (fun k : Fin (P * (M * B)) =>
        (Storage.toArray src)[k / (M * B) * (N * B) + wrapIndex N (ind[k.val]'(by rw [hind]; exact k.isLt)) * B + k % B]'(by
          rw [← Storage.size_eq]
          have hk := k.isLt
          have h1 := Nat.div_lt_of_lt_mul' hk
          have h2 := Nat.mod_lt_of_lt_mul (Nat.mod_lt_of_lt_mul hk)
          have := Nat.mul_mul_add_mul_add_lt_mul_mul h1 (hw k (by rw [hind]; exact hk)) h2
          rw [Nat.mod_mul_left_mod] at this
          lia)) := by
  unfold takeAlongBuf
  split
  · rename_i hB
    subst hB
    simp only [ufold_eq_fold]
    rw [Storage.toArray_fold_chunks (K := M) P _ (fun p hp i hi =>
      (Storage.toArray src)[p * N + wrapIndex N (ind[p * M + i]'(by
          rw [hind]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this))]'(by
        rw [← Storage.size_eq]
        have := Nat.mul_mul_add_mul_add_lt_mul_mul (B := 1) hp (hw _ (by
          rw [hind]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this))
          Nat.one_pos
        simp only [Nat.mul_one, Nat.add_zero] at this hsrc
        exact Nat.lt_of_lt_of_le this hsrc))]
    · apply Array.ext (by simp)
      intro k h₁ h₂
      have hk : k < P * M := by simpa using h₁
      simp only [Array.getElem_ofFn, Storage.toArray_empty, Array.empty_append, Nat.mul_one,
        Nat.mod_one, Nat.add_zero, Nat.div_add_mod']
    · intro p hp acc
      simp only [Storage.get_eq']
      exact Storage.toArray_fold_push' M _ acc
  simp only [ufold_eq_fold]
  rw [Storage.toArray_fold_chunks (K := M * B) P _ (fun p hp r hr =>
    (Storage.toArray src)[p * (N * B) + wrapIndex N (ind[p * (M * B) + r]'(by
        rw [hind]
        have := Nat.mul_add_add_le_of_mul_le (o := r) (len := 1) (Nat.le_refl (P * (M * B))) hp (by lia)
        generalize p * (M * B) = x at *
        lia)) * B + r % B]'(by
      rw [← Storage.size_eq]
      have := Nat.mul_mul_add_mul_add_lt_mul_mul hp (hw (p * (M * B) + r) (by
        rw [hind]
        have := Nat.mul_add_add_le_of_mul_le (o := r) (len := 1) (Nat.le_refl (P * (M * B))) hp (by lia)
        generalize p * (M * B) = x at *
        lia)) (Nat.mod_lt r (Nat.pos_of_ne_zero (n := B) (by rintro rfl; simp at hr)))
      exact Nat.lt_of_lt_of_le this hsrc))]
  · apply Array.ext (by simp)
    intro k h₁ h₂
    have hk : k < P * (M * B) := by simpa using h₁
    simp only [Array.getElem_ofFn, Storage.toArray_empty, Array.empty_append]
    have e1 : k / (M * B) * (M * B) + k % (M * B) = k := Nat.div_add_mod' k (M * B)
    have e2 : k % (M * B) % B = k % B := Nat.mod_mul_left_mod k M B
    simp only [e1, e2]
  · intro p hp acc
    rw [Storage.toArray_fold_chunks (K := B) M _ (fun i hi b hb =>
      (Storage.toArray src)[p * (N * B) + wrapIndex N (ind[(p * M + i) * B + b]'(by
          rw [hind]; exact Nat.mul_add_mul_add_lt_mul_mul' hp hi hb)) * B + b]'(by
        rw [← Storage.size_eq]
        have := Nat.mul_mul_add_mul_add_lt_mul_mul hp (hw _ (by rw [hind]; exact Nat.mul_add_mul_add_lt_mul_mul' hp hi hb)) hb
        lia))]
    · congr 1
      apply Array.ext (by simp)
      intro r h₁ h₂
      have hr : r < M * B := by simpa using h₁
      have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
      simp only [Array.getElem_ofFn]
      have e1 : (p * M + r / B) * B + r % B = p * (M * B) + r := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.div_add_mod']
      simp only [e1]
    · intro i hi acc
      simp only [Storage.get_eq']
      exact Storage.toArray_fold_push' B _ acc

/-- `take_along_axis` for arrays read as `P` slabs of `N * B` entries (`a`) and of `M * B` entries
(`ind`, and the result): see `takeAlongBuf`. -/
def takeAlongSame (a : NDArray α) (ind : NDArray Int) (t : Shape) (P M B N : Nat)
    (ht : t.size = P * (M * B)) (hind : ind.shape.size = P * (M * B))
    (ha : a.shape.size = P * (N * B)) (h : IndicesIn ind N) : NDArray α where
  shape := t
  buf := takeAlongBuf a.buf ind.toArray P M B N (by rw [size_toArray, hind])
    (by rw [a.size_buf, ha]; exact Nat.le_refl _) fun k hk => IndicesIn.wrapIndex_lt_toArray h hk
  size_buf := by
    rw [Storage.size_eq, toArray_takeAlongBuf, Array.size_ofFn, ht]

theorem shape_eq_set_of_set {s r : Shape} {axis : Nat} (hax : axis < s.length) (h : s.set axis 1 = r) :
    s = r.set axis (s.getD axis 0) := by
  rw [← h, List.set_set, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some,
    List.set_getElem_self]

theorem takeAlong_size {s r : Shape} {axis : Nat} (hax : axis < s.length) (h : s.set axis 1 = r) :
    s.size = Shape.size (r.take axis) * (s.getD axis 0 * Shape.size (r.drop (axis + 1))) := by
  conv => lhs; rw [shape_eq_set_of_set hax h]
  rw [size_set_of_lt (by rw [← h, List.length_set]; exact hax)]

theorem takeAlong_ind_lt {a : NDArray α} {ind : NDArray Int} {axis : Nat} {r : Shape}
    (hax : axis < a.ndim) (hs : a.shape.set axis 1 = r ∧ ind.shape.set axis 1 = r) :
    axis < ind.shape.length := by
  have h1 := congrArg List.length hs.1
  have h2 := congrArg List.length hs.2
  simp only [List.length_set] at h1 h2
  simp only [ndim] at hax
  lia

/-- `takeAlongAxis`: when `a` and `ind` have the same shape outside `axis`, no broadcasting is needed
and the result is computed slab by slab (`takeAlongSame`). -/
def takeAlongAxisImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  if hs : a.shape.set axis 1 = r ∧ ind.shape.set axis 1 = r then
    a.takeAlongSame ind (r.set axis (ind.shape.getD axis 0)) (Shape.size (r.take axis))
      (ind.shape.getD axis 0) (Shape.size (r.drop (axis + 1))) (a.shape.getD axis 0)
      (by
        rw [size_set_of_lt (by rw [← hs.2, List.length_set]; exact takeAlong_ind_lt hax hs)])
      (takeAlong_size (takeAlong_ind_lt hax hs) hs.2) (takeAlong_size hax hs.1) h
  else
    ofFn (r.set axis (ind.shape.getD axis 0)) fun j hj =>
      a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
        (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
          (takeAlongAxis_axis_lt ha hi hax) hj)))]'(
        takeAlongAxis_inBounds ha hi hax h hj)

/-- `maskPositions`, in one loop over the entries of the mask. -/
def maskPositionsImpl (mask : NDArray Bool) : Array Nat :=
  ufold mask.shape.size (fun i hi acc =>
    if Storage.get mask.buf i (by rw [mask.size_buf]; exact hi) then acc.push i else acc)
    (Array.emptyWithCapacity mask.shape.size)

theorem toList_maskPositionsImpl (mask : NDArray Bool) :
    (maskPositionsImpl mask).toList = ((mask.toList.zipIdx.filter (·.1)).map (·.2)) := by
  have := Nat.toList_fold_ite_push mask.toArray mask.shape.size (by simp)
  rw [List.take_of_length_le (by simp)] at this
  simp only [maskPositionsImpl, ufold_eq_fold, NDArray.toList, Array.emptyWithCapacity_eq,
    Storage.get_eq']
  exact this

/-- The positions that `maskPositionsImpl` collects are positions of the mask. -/
theorem maskPositionsImpl_lt (mask : NDArray Bool) :
    ∀ i (hi : i < (maskPositionsImpl mask).size),
      (maskPositionsImpl mask)[i] < mask.shape.size := by
  intro i hi
  have hmem : (maskPositionsImpl mask)[i] ∈ (maskPositionsImpl mask).toList := by simp
  rw [toList_maskPositionsImpl] at hmem
  simp only [List.mem_map, List.mem_filter] at hmem
  obtain ⟨⟨x, k⟩, ⟨hk, -⟩, e⟩ := hmem
  have := (List.mem_zipIdx' hk).1
  simp only [length_toList] at this
  simp only at e
  lia

/-- Boolean-mask indexing with the positions `pos` of the `true` entries of the mask, for the subarrays
of `B` entries. -/
def maskIndexBy (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape)
    (pos : Array Nat) (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size) (B : Nat)
    (hB : B = Shape.size (a.shape.drop mask.ndim)) : NDArray α :=
  a.gatherMid (pos.size :: a.shape.drop mask.ndim) 1 pos.size B a.shape.size (by simp [hB])
    (by lia) fun k hk => ⟨pos[k] * B, by
      have e : a.shape.size = mask.shape.size * B := by
        rw [hB, ← h, ← size_append, List.take_append_drop]
      rw [e]
      exact Nat.mul_add_le_mul_of_lt (hpos k hk)⟩

/-- `maskIndex`, with each subarray copied as a contiguous block. -/
def maskIndexImpl (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape) :
    NDArray α :=
  a.maskIndexBy mask h (maskPositionsImpl mask) (maskPositionsImpl_lt mask)
    (Shape.size (a.shape.drop mask.ndim)) rfl

end NDArray

namespace Storage

variable {α : Type u} [Storage α]

/-- Writes, for each `q < Q` in order, the entry `val q` at the position `pos q` of `b`, in place
when the buffer is not shared. -/
@[inline] def scatterSingles (Q : Nat) (pos : (q : Nat) → q < Q → Nat)
    (val : (q : Nat) → q < Q → α) (b : Buf α) (hpos : ∀ q hq, pos q hq < size b) :
    {c : Buf α // size c = size b} :=
  ufold Q (fun q hq (c : {c : Buf α // size c = size b}) =>
    ⟨set c.1 (pos q hq) (val q hq) (by rw [c.2]; exact hpos q hq),
      by rw [size_set, c.2]⟩) ⟨b, rfl⟩

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- Writes, for each block `q < Q` and each `l < R`, the entry `val q l` at the position
`blk q * R + l` of `a`, whose entries are read as `C` blocks of `R` entries. Blocks are written in
order; when two writes go to the same position, the last one stays. In place when the buffer of `a`
is not shared. Blocks of one entry (an index array selecting single entries) are written by one
loop (`Storage.scatterSingles`) instead of a loop per block. -/
@[inline] def scatterBlocks (a : NDArray α) (C Q R : Nat) (hC : a.shape.size = C * R)
    (blk : (q : Nat) → q < Q → {c : Nat // c < C}) (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) :
    NDArray α where
  shape := a.shape
  buf :=
    if hR : R = 1 then
      (Storage.scatterSingles Q (fun q hq => (blk q hq).1) (fun q hq => val q hq 0 (by lia)) a.buf
        (fun q hq => by
          have := (blk q hq).2
          rw [a.size_buf, hC, hR, Nat.mul_one]; exact this)).1
    else
      Storage.scatterRows Q R (fun q hq => (blk q hq, (⟨q, hq⟩ : Fin Q)))
        (fun r l _ => r.1.1 * R + l) (fun r l hl => val r.2.1 r.2.2 l hl) a.buf
        (fun q hq l hl => by
          have := Nat.mul_add_lt_mul_of_lt_of_lt' (blk q hq).2 hl
          rw [a.size_buf, hC]; exact this)
  size_buf := by
    split
    · rw [(Storage.scatterSingles ..).2, a.size_buf]
    · rw [Storage.size_scatterRows, a.size_buf]

theorem mask_size_eq {a : NDArray α} {mask : NDArray Bool} (h : a.shape.take mask.ndim = mask.shape) :
    a.shape.size = mask.shape.size * Shape.size (a.shape.drop mask.ndim) := by
  rw [← h, ← size_append, List.take_append_drop]

/-- Writes `val k l` at entry `l` of the `k`-th subarray of `a` selected by `mask`, for the positions
`pos` of the true entries of the mask. -/
@[inline] def scatterMask (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (pos : Array Nat)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size)
    (val : (k : Nat) → k < pos.size → (l : Nat) → l < Shape.size (a.shape.drop mask.ndim) → α) :
    NDArray α :=
  a.scatterBlocks mask.shape.size pos.size (Shape.size (a.shape.drop mask.ndim)) (mask_size_eq h)
    (fun k hk => ⟨pos[k], hpos k hk⟩) val

/-- `setMaskBy`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def setMaskByImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (pos : Array Nat)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size) (v : NDArray α)
    (hv : BroadcastsTo v.shape (pos.size :: a.shape.drop mask.ndim)) : NDArray α :=
  if h1 : v.shape.size = 1 then
    -- A single value: no broadcasting.
    let x := Storage.get v.buf 0 (by rw [v.size_buf, h1]; exact Nat.one_pos)
    a.scatterMask mask h pos hpos fun _ _ _ _ => x
  else
    let vb := v.broadcastIfNeeded (pos.size :: a.shape.drop mask.ndim) hv
    let R := Shape.size (a.shape.drop mask.ndim)
    a.scatterMask mask h pos hpos fun k hk l hl =>
      Storage.get vb.buf (k * R + l) (by
        rw [vb.size_buf, shape_broadcastIfNeeded, size_cons]
        exact Nat.mul_add_lt_mul_of_lt_of_lt' hk hl)

/-- `fillMask`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def fillMaskImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (x : α) : NDArray α :=
  a.scatterMask mask h (maskPositionsImpl mask) (maskPositionsImpl_lt mask) fun _ _ _ _ => x

theorem indexArray_size_eq {a : NDArray α} {axis : Nat} (hax : axis < a.ndim) :
    a.shape.size = (Shape.size (a.shape.take axis) * a.shape.getD axis 0) *
      Shape.size (a.shape.drop (axis + 1)) := by
  have hax' : axis < a.shape.length := hax
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some, Nat.mul_assoc,
    size_take_mul_drop hax']

/-- Writes `val q l` at the entries `l` of the blocks of `a` selected by `ind` along `axis`, block
`q = p * M + m` being the block of the `p`-th position of the axes before `axis` and of the entry `m`
of `ind`, in row-major order. -/
@[inline] def scatterAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0))
    (val : (q : Nat) → q < Shape.size (a.shape.take axis) * ind.shape.size → (l : Nat) →
      l < Shape.size (a.shape.drop (axis + 1)) → α) : NDArray α :=
  let n := a.shape.getD axis 0
  let M := ind.shape.size
  a.scatterBlocks (Shape.size (a.shape.take axis) * n) (Shape.size (a.shape.take axis) * M)
    (Shape.size (a.shape.drop (axis + 1))) (indexArray_size_eq hax)
    (fun q hq => ⟨q / M * n + wrapIndex n (ind.toArray[q % M]'(by
        rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)), by
      have h1 := Nat.div_lt_of_lt_mul' hq
      have h2 := IndicesIn.wrapIndex_lt_toArray h (i := q % M) (by
        rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)
      exact Nat.mul_add_lt_mul_of_lt_of_lt' h1 h2⟩)
    val

/-- `setIndexArray`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def setIndexArrayImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (v : NDArray α)
    (hv : BroadcastsTo v.shape (takeShape a.shape ind.shape axis)) : NDArray α :=
  if h1 : v.shape.size = 1 then
    -- A single value: no broadcasting.
    let x := Storage.get v.buf 0 (by rw [v.size_buf, h1]; exact Nat.one_pos)
    a.scatterAxis ind axis hax h fun _ _ _ _ => x
  else
    let vb := v.broadcastIfNeeded (takeShape a.shape ind.shape axis) hv
    let R := Shape.size (a.shape.drop (axis + 1))
    a.scatterAxis ind axis hax h fun q hq l hl =>
      Storage.get vb.buf (q * R + l) (by
        rw [vb.size_buf, shape_broadcastIfNeeded, takeShape, size_append, size_append,
          ← Nat.mul_assoc]
        exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl)

/-- `fillIndexArray`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def fillIndexArrayImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (x : α) : NDArray α :=
  a.scatterAxis ind axis hax h fun _ _ _ _ => x

end NDArray

end Numeric
