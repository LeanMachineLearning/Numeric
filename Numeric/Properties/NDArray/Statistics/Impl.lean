/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Statistics.Impl
import all Numeric.NDArray.Statistics.Impl
public import Numeric.Properties.NDArray.Reduce
public import Numeric.Properties.NDArray.Scan
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Scan

/-!
# Properties of `Numeric.NDArray.Statistics.Impl`

The theorems about the code of the statistical functions that the `@[csimp]` theorems of
`Numeric.NDArray.Statistics` use:

* `reduceArgBlock_eq`, `reduceArgStride_eq`: the kernels of `reduceArgBestImpl?` are reductions with
  `argBestList`.
* `getElem_toArray_withInitialRows`: the entries of the buffer with a row of `init` at the start of
  each block.
* `shape_cumulativeImpl`, `getElem_cumulativeImpl`: the entry of `cumulativeImpl` at `j` folds the
  entries of the line through `j`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

section ArgMaxMin

variable [LT α] [DecidableLT α] [BEq α]

omit [LT α] [DecidableLT α] [BEq α] in
/-- `reduceArgBlock` is the reduction with `argBestList better`, when no entry is better than an
entry `x` with `stop x`. -/
theorem reduceArgBlock_eq (better : α → α → Bool) (stop : α → Bool)
    (hstop : ∀ x y, stop x = true → better y x = false) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (hn : 0 < blockMid a.shape p c) :
    a.reduceArgBlock better stop m hm keepdims p c hb h1 hn =
      a.reduce (argBestList better ·.toList) m hm keepdims := by
  apply NDArray.ext (by simp [reduceArgBlock])
  intro j hj1 hj2
  have hj : InBounds j (reduceShape m a.shape keepdims) := hj1
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [h1, Nat.div_one] at hdiv
  rw [h1, Nat.mod_one] at hmod
  rw [getElem_reduce, getElem_eq_toArray]
  simp only [reduceArgBlock, toArray, Storage.toArray_ofFn, Array.getElem_ofFn,
    Storage.argRange_eq better stop hstop]
  congr 1
  have hk := inBounds_reduceKept hj
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < (Storage.toArray a.buf).size),
      (Storage.toArray a.buf)[x] = (Storage.toArray a.buf)[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_toList]
    rw [← size_toArray, size_toArray_fiber_block hm hb]
  · intro r hr1 hr2
    simp only [List.getElem_ofFn, NDArray.toList, Array.getElem_toList]
    rw [getElem_toArray_fiber_block a m hm hb]
    simp only [toArray]
    apply hX
    rw [h1, Nat.mul_one, ← hdiv, ← hmod, Nat.add_zero]

omit [LT α] [DecidableLT α] [BEq α] in
/-- `reduceArgStride` is the reduction with `argBestList better`. -/
theorem reduceArgStride_eq (better : α → α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (hn : 0 < blockMid a.shape p c) :
    a.reduceArgStride better m hm keepdims p c hb hn =
      a.reduce (argBestList better ·.toList) m hm keepdims := by
  apply NDArray.ext (by simp [reduceArgStride])
  intro j hj1 hj2
  have hj : InBounds j (reduceShape m a.shape keepdims) := hj1
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [getElem_reduce, getElem_eq_toArray]
  simp only [reduceArgStride, toArray, Storage.toArray_ofFn2, Array.getElem_ofFn]
  rw [Storage.argStride_eq _ _ _ _ _ _ _ hn]
  congr 1
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < (Storage.toArray a.buf).size),
      (Storage.toArray a.buf)[x] = (Storage.toArray a.buf)[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_toList]
    rw [← size_toArray, size_toArray_fiber_block hm hb]
  · intro r hr1 hr2
    simp only [List.getElem_ofFn, NDArray.toList, Array.getElem_toList]
    rw [getElem_toArray_fiber_block a m hm hb]
    simp only [toArray]
    apply hX
    rw [← hdiv, ← hmod, Nat.add_mul]
    ac_rfl

end ArgMaxMin

theorem getElem_toArray_withInitialRows (a : NDArray α) (init : α) (outer L inner : Nat)
    (h : a.shape.size = outer * L * inner) {o t i : Nat} (ho : o < outer) (ht : t < L + 1)
    (hi : i < inner) :
    (Storage.toArray (a.withInitialRows init outer L inner h))[(o * (L + 1) + t) * inner + i]'(by
        simp only [withInitialRows, Storage.toArray_ofFn2, Array.size_ofFn]
        rw [← Nat.mul_assoc]
        exact Nat.mul_add_mul_add_lt_mul_mul ho ht hi) =
      if h0 : t = 0 then init
      else a.toArray[(o * L + (t - 1)) * inner + i]'(by
        rw [size_toArray, h]; exact Nat.mul_add_mul_add_lt_mul_mul ho (by lia) hi) := by
  have hti : t * inner + i < (L + 1) * inner := Nat.mul_add_lt_mul_of_lt_of_lt' ht hi
  have e : (o * (L + 1) + t) * inner + i = (L + 1) * inner * o + (t * inner + i) := by
    rw [Nat.add_mul, Nat.mul_comm ((L + 1) * inner) o, Nat.mul_assoc]
    lia
  have hpos : 0 < (L + 1) * inner := by lia
  have h1 : ((o * (L + 1) + t) * inner + i) / ((L + 1) * inner) = o := by
    rw [e, Nat.mul_add_div hpos, Nat.div_eq_of_lt hti, Nat.add_zero]
  have h2 : ((o * (L + 1) + t) * inner + i) % ((L + 1) * inner) = t * inner + i := by
    rw [e, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hti
  simp only [withInitialRows, Storage.toArray_ofFn2, Array.getElem_ofFn, h1, h2]
  cases t with
  | zero => simp [hi]
  | succ s =>
    have hs : ¬ ((s + 1) * inner + i < inner) := by rw [Nat.succ_mul]; lia
    simp only [hs, ↓reduceDIte, Nat.add_one_ne_zero, Storage.get_eq', toArray]
    congr 1
    rw [Nat.add_sub_cancel, Nat.add_mul (o * L), Nat.succ_mul]
    generalize s * inner = x
    generalize o * L * inner = y
    lia

theorem shape_cumulativeImpl (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) :
    (a.cumulativeImpl f init k hk includeInitial).shape =
      cumulativeShape a.shape k hk includeInitial := by
  unfold cumulativeImpl
  split <;> rfl

/-- The entry of `cumulativeImpl` at `j` folds, from the first one, the entries of the line through
`j` along `k` whose coordinate is below `j[k]` (at most `j[k]` without `includeInitial`). -/
theorem getElem_cumulativeImpl (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) (j : List Nat)
    (hc : InBounds j (cumulativeShape a.shape k hk includeInitial)) :
    (a.cumulativeImpl f init k hk includeInitial)[j]'(by rwa [shape_cumulativeImpl]) =
      foldFirstList f init ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape hc)).take
        (j[k]'(lt_length_of_inBounds_set hk hc) + if includeInitial then 0 else 1)) := by
  have hj0 : InBounds (j.set k 0) (a.shape.set k 1) := inBounds_set_zero_of_cumulativeShape hc
  have hjk : k < j.length := lt_length_of_inBounds_set hk hc
  have hp := inBounds_set_parts hk hc
  have ho := flatIndex_lt hp.1
  have hi := flatIndex_lt hp.2
  have hlt := getElem_lt_of_cumulativeShape hc
  have e1 : (j.set k 0).take k = j.take k := by
    rw [List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
  have e2 : (j.set k 0).drop (k + 1) = j.drop (k + 1) := List.drop_set_of_lt (by lia)
  -- the entries of the line through `j`
  have hline : ∀ (r : Nat) (hr : r < a.shape[k]),
      (a.line k hk (j.set k 0) hj0)[r]'(by simpa using hr) =
        a.toArray[(flatIndex (a.shape.take k) (j.take k) * a.shape[k] + r) * blockInner a.shape k 1 +
          flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))]'(by
            rw [size_toArray, size_eq_block a.shape k 1, blockMid_one hk]
            exact Nat.mul_add_mul_add_lt_mul_mul ho hr hi) := by
    intro r hr
    rw [getElem_line_block]
    simp only [e1, e2]
  have ho' : flatIndex (a.shape.take k) (j.take k) < blockOuter a.shape k := ho
  have hi' : flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1)) < blockInner a.shape k 1 := hi
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < a.toArray.size),
      a.toArray[x] = a.toArray[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  rw [getElem_eq_toArray]
  unfold cumulativeImpl
  split
  · rename_i hinc
    subst hinc
    simp only [↓reduceIte, Nat.add_zero] at hlt ⊢
    have hj' : j[k] < a.shape[k] + 1 := hlt
    have hq := flatIndex_set_block hk (a.shape[k] + 1) (j := j)
      (by simpa [cumulativeShape] using hc)
    have hS := Storage.scanEntry_mk f (blockOuter a.shape k) (a.shape[k] + 1) (blockInner a.shape k 1)
      2 (Storage.toArray (a.withInitialRows init (blockOuter a.shape k) a.shape[k]
        (blockInner a.shape k 1) (by rw [size_eq_block a.shape k 1, blockMid_one hk])))
      (by simp [withInitialRows, Nat.mul_assoc]) ho' hj' hi'
    simp only [toArray, Storage.toArray_scanBlock]
    simp only [cumulativeShape, ↓reduceIte]
    simp only [hq, Array.getElem_ofFn]
    simp only [hS]
    have hW := fun {t : Nat} (ht : t < a.shape[k] + 1) =>
      getElem_toArray_withInitialRows a init (blockOuter a.shape k) a.shape[k] (blockInner a.shape k 1)
        (by rw [size_eq_block a.shape k 1, blockMid_one hk]) ho' ht hi'
    split
    · rename_i h2
      rw [hW hj']
      split
      · rename_i h0
        simp only [h0, List.take_zero]
        rfl
      · rename_i h0
        have h1 : j[k] = 0 + 1 := by lia
        rw [foldFirstList_take_succ' f init _ h1 (by simp; lia)]
        rw [Nat.fold_zero, hline 0 (by lia)]
        simp only [toArray]
        exact hX (by congr 2; lia) _
    · rename_i h2
      have h1 : j[k] = (j[k] - 1) + 1 := by lia
      rw [foldFirstList_take_succ' f init _ h1 (by simp; lia)]
      rw [Nat.fold_congr (show j[k] + 1 - 2 = j[k] - 1 by lia)]
      rw [hW (by lia), hline 0 (by lia)]
      simp only [show ¬ (2 - 1 = 0) by lia, ↓reduceDIte]
      congr 1
      · funext u hu acc
        rw [hW (by lia), hline (u + 1) (by lia)]
        simp only [show ¬ (2 + u = 0) by lia, ↓reduceDIte]
        congr 1
        exact hX (by congr 2; lia) _
  · rename_i hinc
    simp only [Bool.not_eq_true] at hinc
    subst hinc
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    have hj' : j[k] < a.shape[k] := by lia
    have hq := flatIndex_set_block hk (a.shape[k]) (j := j) (by simpa [cumulativeShape] using hc)
    have hS := Storage.scanEntry_mk f (blockOuter a.shape k) a.shape[k] (blockInner a.shape k 1) 1
      (Storage.toArray a.buf) (by rw [← Storage.size_eq, a.size_buf, size_eq_block a.shape k 1,
        blockMid_one hk]) ho' hj' hi'
    simp only [toArray, Storage.toArray_scanBlock]
    simp only [cumulativeShape, Bool.false_eq_true, ↓reduceIte]
    simp only [hq, Array.getElem_ofFn]
    simp only [hS]
    rw [foldFirstList_take_succ _ _ _ _ (by simpa using hj'), hline 0 (by lia)]
    split
    · rename_i h1
      rw [Nat.fold_congr (show j[k] = 0 by lia), Nat.fold_zero]
      simp only [toArray]
      exact hX (by congr 2; lia) _
    · rename_i h1
      rw [Nat.fold_congr (show j[k] + 1 - 1 = j[k] by lia)]
      congr 1
      · funext u hu acc
        rw [hline (u + 1) (by lia)]
        simp only [toArray]
        congr 1
        exact hX (by congr 2; lia) _

end NDArray

end Numeric
