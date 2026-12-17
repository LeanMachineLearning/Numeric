/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Edit
public import Numeric.Spec.NDArray.AdvancedIndex
import all Numeric.NDArray.Edit
import all Numeric.NDArray.Basic

/-!
# Properties of `Numeric.NDArray.Edit`

`append?` is `concat?` (`append?_none`, `append?_some`). `delete?` is the `take` of the positions
`deleteKeep` (`delete?_eq`, `delete?_none_eq`), which are, in increasing order
(`pairwise_deleteKeep`), the positions that are not deleted (`mem_deleteKeep`); `getElem_take` and
`getElem_keepIndices` then give the entries. The same holds for `deleteMask?` and `maskKeep`.
`insert?` is `insertAssemble` (`insertAssemble_eq`), the `take` of the concatenation at the positions
`insertTable`, whose entry `p` is `insertSource`: the `r`-th inserted value at the `r`-th insertion
position, the entries of `a` in order elsewhere (`insertTable_eq`).
-/

public section

universe u

namespace Numeric

open Shape

theorem mem_deleteKeep {n : Nat} {obj : List Int} {p : Nat} :
    p ∈ deleteKeep n obj ↔ p < n ∧ ∀ i ∈ obj, wrapIndex n i ≠ p := by
  simp [deleteKeep]

theorem pairwise_deleteKeep (n : Nat) (obj : List Int) : (deleteKeep n obj).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_maskKeep {mask : List Bool} {p : Nat} :
    p ∈ maskKeep mask ↔ ∃ h : p < mask.length, mask[p] = false := by
  simp only [maskKeep, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨h, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] using hm⟩
  · rintro ⟨h, hm⟩
    exact ⟨h, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] using hm⟩

theorem pairwise_maskKeep (mask : List Bool) : (maskKeep mask).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

@[simp] theorem shape_keepIndices (keep : List Nat) : (keepIndices keep).shape = [keep.length] := by
  rfl

/-- The `r`-th position of the index array is the `r`-th kept position. -/
theorem getElem_keepIndices (keep : List Nat) (r : Nat) (h : InBounds [r] (keepIndices keep).shape) :
    (keepIndices keep)[[r]] = ((keep[r]'(by simpa [InBounds] using h) : Nat) : Int) := by
  rw [NDArray.getElem_eq_toArray]
  simp [keepIndices, NDArray.toArray_ofArray, flatIndex]


/-! ### `insert` -/

/-- The source of position `p` of the result of `insert`: `N + r` for the last inserted value `r`
at `p`, otherwise the number of earlier positions that are not insertion positions (the next entry
of `a`), or `0` if positions coincide (NumPy then broadcasts the only entry of `a`). -/
@[expose] def insertSource (N : Nat) (pos : List Nat) (p : Nat) : Nat :=
  match NDArray.lastIdxOf? p pos with
  | some r => N + r
  | none => if pos.Nodup then ((List.range p).filter fun q => q ∉ pos).length else 0

theorem lastIdxOf?_eq_none_iff {p : Nat} {pos : List Nat} :
    NDArray.lastIdxOf? p pos = none ↔ p ∉ pos := by
  simp only [NDArray.lastIdxOf?, Option.map_eq_none_iff, List.getLast?_eq_none_iff,
    List.filter_eq_nil_iff, beq_iff_eq]
  constructor
  · intro h hp
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hp
    exact h (p, i) (List.mem_zipIdx_iff_getElem?.2 (by simp [← he, List.getElem?_eq_getElem hi])) rfl
  · intro h x hx he
    apply h
    obtain ⟨hi, hx1⟩ := List.mem_zipIdx' hx
    rw [← he, hx1]
    exact List.getElem_mem hi

theorem foldl_insertTable (N : Nat) (pos : List Nat) : ∀ m : Nat,
    (List.range m).foldl (NDArray.insertStep N pos) ([], 0) =
      ((List.range m).map (insertSource N pos), ((List.range m).filter fun q => q ∉ pos).length)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_insertTable N pos m]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil,
      List.filter_append, List.filter_cons, List.filter_nil, insertSource, NDArray.insertStep]
    cases h : NDArray.lastIdxOf? m pos with
    | some r =>
      have hm : m ∈ pos := by
        by_cases hm : m ∈ pos
        · exact hm
        · rw [lastIdxOf?_eq_none_iff.2 hm] at h; cases h
      simp [hm]
    | none =>
      have hm : m ∉ pos := lastIdxOf?_eq_none_iff.1 h
      by_cases hn : pos.Nodup <;> simp [hm, hn]

/-- Position `p` of the result of `insert` comes from position `insertSource N pos p` of the
concatenation of `a` and the inserted values. -/
theorem insertTable_eq (N : Nat) (pos : List Nat) :
    NDArray.insertTable N pos = (List.range (N + pos.length)).map (insertSource N pos) := by
  unfold NDArray.insertTable
  rw [foldl_insertTable]

@[simp] theorem length_insertTable (N : Nat) (pos : List Nat) :
    (NDArray.insertTable N pos).length = N + pos.length := by
  simp [insertTable_eq]

namespace NDArray

variable {α : Type u} [Storage α]

theorem append?_none (a v : NDArray α) : a.append? v none = concat? [a.ravel, v.ravel] (some 0) := by
  rfl

theorem append?_some (a v : NDArray α) (ax : Int) : a.append? v (some ax) = concat? [a, v] (some ax) := by
  rfl

theorem deleteTarget_some (a : NDArray α) {ax : Int} {k : Nat} (h : normalizeAxis a.ndim ax = some k) :
    a.deleteTarget (some ax) = some ⟨a, k, normalizeAxis_lt h⟩ := by
  unfold deleteTarget
  dsimp only
  split
  · rename_i k' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'; rw [h] at h'; cases h'

/-- `delete` along an axis: the `take` of the remaining positions, if the positions are in range. -/
theorem delete?_eq (a : NDArray α) (obj : List Int) {ax : Int} {k : Nat}
    (h : normalizeAxis a.ndim ax = some k)
    (hv : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0) = true) :
    a.delete? obj (some ax) = some (a.take (keepIndices (deleteKeep (a.shape.getD k 0) obj)) k
      (normalizeAxis_lt h) (keepIndices_valid lt_of_mem_deleteKeep)) := by
  unfold delete?
  rw [deleteTarget_some a h]
  simp only [Option.bind_eq_bind, Option.bind_some, hv, ↓reduceIte]

/-- `delete` without an axis works on the flattened array. -/
theorem delete?_none_eq (a : NDArray α) (obj : List Int)
    (hv : obj.all (fun i => -(a.shape.size : Int) ≤ i && i < a.shape.size) = true) :
    a.delete? obj none = some (a.ravel.take (keepIndices (deleteKeep a.shape.size obj)) 0
      (by simp [ravel, flatten, reshape, ndim]) (keepIndices_valid (by
        intro p hp; simpa [ravel, flatten, reshape] using lt_of_mem_deleteKeep p hp))) := by
  unfold delete? deleteTarget
  have hv' : obj.all (fun i => -(a.ravel.shape.getD 0 0 : Int) ≤ i && i < a.ravel.shape.getD 0 0) =
      true := by simpa [ravel, flatten, reshape] using hv
  simp only [Option.bind_eq_bind, Option.bind_some, hv', ↓reduceIte]
  rfl

/-- `delete?` fails on a position out of range. -/
theorem delete?_eq_none (a : NDArray α) (obj : List Int) {ax : Int} {k : Nat}
    (h : normalizeAxis a.ndim ax = some k)
    (hv : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0) = false) :
    a.delete? obj (some ax) = none := by
  unfold delete?
  rw [deleteTarget_some a h]
  simp only [Option.bind_eq_bind, Option.bind_some, hv, Bool.false_eq_true, ↓reduceIte]

/-- `delete` with a mask along an axis: the `take` of the positions where the mask is false. -/
theorem deleteMask?_eq (a : NDArray α) (mask : List Bool) {ax : Int} {k : Nat}
    (h : normalizeAxis a.ndim ax = some k) (hm : mask.length = a.shape.getD k 0) :
    a.deleteMask? mask (some ax) = some (a.take (keepIndices (maskKeep mask)) k
      (normalizeAxis_lt h) (keepIndices_valid (hm ▸ lt_of_mem_maskKeep))) := by
  unfold deleteMask?
  rw [deleteTarget_some a h]
  simp only [Option.bind_eq_bind, Option.bind_some, hm, ↓reduceDIte]


/-- `insertAssemble` is the `take`, along the axis, of the concatenation of `a` and the values, at
the positions `insertTable`. -/
theorem insertAssemble_eq (arr V c : NDArray α) (k : Nat) (pos : List Nat)
    (hc : concat? [arr, V] (some (k : Int)) = some c) (hk : k < c.ndim)
    (h : IndicesIn (keepIndices (insertTable (arr.shape.getD k 0) pos)) (c.shape.getD k 0)) :
    insertAssemble arr V k pos = some (c.take (keepIndices (insertTable (arr.shape.getD k 0) pos))
      k hk h) := by
  unfold insertAssemble
  rw [hc]
  simp only [Option.bind_eq_bind, Option.bind_some, hk, h, ↓reduceDIte]

end NDArray

end Numeric
