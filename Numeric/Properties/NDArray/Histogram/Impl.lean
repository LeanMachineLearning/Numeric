/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Histogram.Impl
import all Numeric.NDArray.Histogram.Impl
public import Numeric.ForLean.Fold

/-!
# Properties of `Numeric.NDArray.Histogram.Impl`

What the loops of `bincount` compute, which the `@[csimp]` theorems of `Numeric.NDArray.Histogram`
use: the folds of lists of the specifications, over the entries of `x` (and of the weights) in
order. `binsNonneg_eq`, `binsLength_eq`, `toArray_binCountsBuf` and `toArray_binWeightsBuf` state
them; `Storage.fold_get_eq_foldl` and `Storage.fold_get2_eq_foldl_zip` turn a loop over the
positions of buffers into a fold of their lists of entries.
-/

public section

universe u

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

theorem toArray_modifyBuf (b : Buf α) (k : Nat) (f : α → α) :
    toArray (modifyBuf b k f) = (toArray b).modify k f := by
  unfold modifyBuf
  split
  · rename_i hk
    apply Array.ext (by simp [← size_eq])
    intro i h₁ h₂
    rw [Array.getElem_modify]
    simp only [toArray_set, Array.getElem_set]
    by_cases e : k = i
    · subst e; simp
    · simp [e]
  · rename_i hk
    apply Array.ext (by simp)
    intro i h₁ h₂
    rw [Array.getElem_modify]
    have : ¬ k = i := by rintro rfl; rw [size_eq] at hk; exact hk h₁
    simp [this]

/-- A loop over the positions of a buffer that reads its entries in order is a fold of its list of
entries. -/
theorem fold_get_eq_foldl {δ : Type u} {γ : Type} (b : Buf α) (n : Nat) (hn : size b = n)
    (f : α → γ) (g : δ → γ → δ) (init : δ) :
    Nat.fold n (fun i hi acc => g acc (f (get b i (by rw [hn]; exact hi)))) init =
      ((toArray b).toList.map f).foldl g init := by
  rw [List.foldl_map, Array.foldl_toList,
    Array.foldl_eq_fold_of_size_eq (toArray b) n (by rw [← size_eq, hn])]
  simp only [get_eq]

/-- `fold_get_eq_foldl` for two buffers read at the same positions: a fold of the pairs of their
entries. -/
theorem fold_get2_eq_foldl_zip {β : Type} [Storage β] {δ γ ε : Type} (b : Buf α) (c : Buf β)
    (n : Nat) (hb : size b = n) (hc : size c = n) (f : α → γ) (f' : β → ε) (g : δ → γ × ε → δ)
    (init : δ) :
    Nat.fold n (fun i hi acc => g acc (f (get b i (by rw [hb]; exact hi)),
        f' (get c i (by rw [hc]; exact hi)))) init =
      (((toArray b).toList.map f).zip ((toArray c).toList.map f')).foldl g init := by
  have hz : (((toArray b).map f).zip ((toArray c).map f')).size = n := by
    simp [← size_eq, hb, hc]
  rw [← Array.toList_map, ← Array.toList_map, ← Array.toList_zip, Array.foldl_toList,
    Array.foldl_eq_fold_of_size_eq _ n hz]
  simp only [Array.getElem_zip, Array.getElem_map, get_eq]

end Storage

namespace NDArray

variable {α : Type} [Storage α]

theorem binsNonneg_eq [AsType α Int64] (x : NDArray α) :
    binsNonneg x = (x.toList.map binInt).all (0 ≤ ·) := by
  apply Bool.eq_iff_iff.2
  rw [binsNonneg, uall_eq_true_iff, List.all_eq_true]
  constructor
  · intro H v hv
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hv
    have hk' : k < x.shape.size := by simpa [toList] using hk
    have := H k hk'
    rw [← e]
    simpa [toList, toArray, Storage.get_eq] using this
  · intro H k hk
    have hk' : k < (x.toList.map binInt).length := by simpa [toList] using hk
    have := H _ (List.getElem_mem hk')
    simpa [toList, toArray, Storage.get_eq] using this

theorem binsLength_eq [AsType α Int64] (x : NDArray α) (minlength : Nat) :
    binsLength x minlength =
      Max.max (((x.toList.map binInt).map Int.toNat).foldl (fun m v => Max.max m (v + 1)) 0)
        minlength := by
  rw [binsLength, ufold_eq_fold,
    Storage.fold_get_eq_foldl x.buf x.shape.size x.size_buf (fun v => (binInt v).toNat)
      (fun m v => Max.max m (v + 1)) 0]
  simp [toList, toArray, List.map_map, Function.comp_def]

theorem toArray_binCountsBuf [AsType α Int64] (x : NDArray α) (len : Nat) :
    Storage.toArray (binCountsBuf x len) =
      ((x.toList.map binInt).map Int.toNat).foldl (fun acc v => acc.modify v (· + 1))
        (Array.replicate len 0) := by
  rw [binCountsBuf, ufold_eq_fold, Nat.apply_fold_eq_fold Storage.toArray _ _
    (fun i hi acc => acc.modify (binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat
      (· + 1)) (fun _ _ _ => Storage.toArray_modifyBuf ..),
    Storage.fold_get_eq_foldl x.buf x.shape.size x.size_buf (fun v => (binInt v).toNat)
      (fun (acc : Array Nat) (v : Nat) => acc.modify v (· + 1))]
  have e : (Array.ofFn fun (_ : Fin len) => (0 : Nat)) = Array.replicate len 0 := by
    apply Array.ext <;> simp
  simp [toList, toArray, List.map_map, Function.comp_def, e]

theorem toArray_binWeightsBuf {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    (x : NDArray α) (w : NDArray β) (hw : w.shape.size = x.shape.size) (len : Nat) :
    Storage.toArray (binWeightsBuf x w hw len) =
      (((x.toList.map binInt).map Int.toNat).zip (w.toList.map AsType.cast)).foldl
        (fun acc p => acc.modify p.1 (· + p.2)) (Array.replicate len 0) := by
  rw [binWeightsBuf, ufold_eq_fold, Nat.apply_fold_eq_fold Storage.toArray _ _
    (fun i hi acc => acc.modify (binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat
      (· + (AsType.cast (Storage.get w.buf i (by rw [w.size_buf, hw]; exact hi)) : Float)))
      (fun _ _ _ => Storage.toArray_modifyBuf ..),
    Storage.fold_get2_eq_foldl_zip x.buf w.buf x.shape.size x.size_buf (by rw [w.size_buf, hw])
      (fun v => (binInt v).toNat) (fun v => (AsType.cast v : Float))
      (fun (acc : Array Float) (p : Nat × Float) => acc.modify p.1 (· + p.2))]
  have e : (Array.ofFn fun (_ : Fin len) => (0 : Float)) = Array.replicate len 0 := by
    apply Array.ext <;> simp
  simp [toList, toArray, List.map_map, Function.comp_def, e]

/-- `histCountsBuf` counts, in order, the bins of the entries in the range. -/
theorem toArray_histCountsBuf (f : α → Float) (a : NDArray α) (edges : Array Float)
    (first last denom : Float) (n : Nat) :
    Storage.toArray (histCountsBuf f a edges first last denom n) =
      ((((a.toList.map f).filter fun x => first ≤ x && x ≤ last).map
        (histBin edges first denom n)).foldl (fun acc v => acc.modify v (· + 1))
        (Array.replicate n 0)) := by
  rw [histCountsBuf, ufold_eq_fold, Nat.apply_fold_eq_fold Storage.toArray _ _
    (fun i hi acc =>
      let x := f (Storage.get a.buf i (by rw [a.size_buf]; exact hi))
      if first ≤ x && x ≤ last then acc.modify (histBin edges first denom n x) (· + 1) else acc)
    (fun _ _ _ => by dsimp only; split <;> simp [Storage.toArray_modifyBuf]),
    Storage.fold_get_eq_foldl a.buf a.shape.size a.size_buf f
      (fun (acc : Array Nat) (x : Float) =>
        if first ≤ x && x ≤ last then acc.modify (histBin edges first denom n x) (· + 1) else acc)]
  have e : (Array.ofFn fun (_ : Fin n) => (0 : Nat)) = Array.replicate n 0 := by
    apply Array.ext <;> simp
  simp only [List.foldl_map, List.foldl_filter, toList, toArray, e, Storage.toArray_ofFn]

end NDArray

end Numeric
