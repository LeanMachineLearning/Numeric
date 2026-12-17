/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Split
import all Numeric.NDArray.Split
public import Numeric.Spec.NDArray.AdvancedIndex
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Index
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort
import all Numeric.NDArray.AdvancedIndex

/-!
# Properties of `Numeric.NDArray.Split`

The theorems about the definitions of `Numeric.NDArray.Split`: the shape and the entries of a piece
(`getElem_sliceAxis`), the pieces of a split, and the lengths of NumPy's sections.
-/

public section

universe u

namespace Numeric

open Shape

@[simp] theorem length_sectionPoints (n s : Nat) : (sectionPoints n s).length = s + 1 := by
  simp [sectionPoints]

theorem getElem_sectionPoints (n s i : Nat) (hi : i < (sectionPoints n s).length) :
    (sectionPoints n s)[i] = i * (n / s) + min i (n % s) := by
  simp [sectionPoints]

/-- NumPy's sections: piece `i` has `n / s + 1` entries for `i < n % s`, and `n / s` after. -/
theorem sectionPoints_sub (n s i : Nat) (hi : i + 1 < (sectionPoints n s).length) :
    (sectionPoints n s)[i + 1] - (sectionPoints n s)[i] =
      n / s + if i < n % s then 1 else 0 := by
  rw [getElem_sectionPoints, getElem_sectionPoints, Nat.succ_mul]
  split <;> lia

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_sliceAxis (a : NDArray α) (k : Nat) (hk : k < a.ndim) (start len : Nat)
    (h : start + len ≤ a.shape.getD k 0) :
    (a.sliceAxis k hk start len h).shape = a.shape.take k ++ (len :: a.shape.drop (k + 1)) := by
  simp [sliceAxis, takeShape, rangeIndices]

/-- The source of an entry of a piece is inside `a`. -/
theorem inBounds_slice_source {s : Shape} {k start len : Nat} (hk : k < s.length)
    (h : start + len ≤ s.getD k 0) {j : List Nat} (hj : InBounds j (s.take k ++ (len :: s.drop (k + 1)))) :
    InBounds (j.take k ++ (start + j.getD k 0) :: j.drop (k + 1)) s := by
  have hjl := hj.length_eq
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at hjl
  have hlen : k < j.length := by lia
  have hl : (j.take k).length = (s.take k).length := by simp only [List.length_take]; lia
  have hjk : j.drop k = j.getD k 0 :: j.drop (k + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.drop_eq_getElem_cons hlen
  have hj' := hj
  rw [← List.take_append_drop k j, hjk] at hj'
  have h1 := hj'.append_left hl
  have h2 := hj'.append_right hl
  have hs : s = s.take k ++ (s.getD k 0 :: s.drop (k + 1)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [hs]
  exact inBounds_append h1 ⟨by have := h2.1; lia, h2.2⟩

/-- The entry of a piece at `j` is the entry of `a` at `j` shifted by `start` along the axis `k`. -/
theorem getElem_sliceAxis (a : NDArray α) (k : Nat) (hk : k < a.ndim) (start len : Nat)
    (h : start + len ≤ a.shape.getD k 0) (j : List Nat)
    (hj : InBounds j (a.sliceAxis k hk start len h).shape) :
    (a.sliceAxis k hk start len h)[j] =
      a[j.take k ++ (start + j.getD k 0) :: j.drop (k + 1)]'(inBounds_slice_source hk h
        (by simpa using hj)) := by
  have e : a.sliceAxis k hk start len h =
      a.take (rangeIndices start len) k hk (rangeIndices_valid h) := rfl
  rw [getElem_of_eq e, getElem_take]
  have hj' : InBounds j (a.shape.take k ++ (len :: a.shape.drop (k + 1))) := by simpa using hj
  have hjl := hj'.length_eq
  have hk' : k < a.shape.length := hk
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at hjl
  have hlen : k < j.length := by lia
  have hjk : j.drop k = j.getD k 0 :: j.drop (k + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.drop_eq_getElem_cons hlen
  have hn : (rangeIndices start len).ndim = 1 := by simp [rangeIndices, ndim]
  apply getElem_congr
  simp only [hn, hjk, List.take_succ_cons, List.take_zero]
  congr 2
  rw [getElem_eq_toArray]
  simp only [rangeIndices, toArray_ofArray, Array.getElem_ofFn]
  have hf : ∀ (x : Nat) (s : Shape) (hs : s = [len]), flatIndex s [x] = x := by
    intro x s hs; subst hs; simp [flatIndex]
  simp only [wrapIndex, hf _ _ (shape_ofArray _ _ _)]
  push_cast
  generalize j.getD k 0 = m
  split <;> lia

/-- The number of pieces between division points. -/
@[simp] theorem length_piecesBetween (a : NDArray α) (k : Nat) (hk : k < a.ndim) :
    ∀ (ps : List Nat) (h : ∀ p ∈ ps, p ≤ a.shape.getD k 0),
      (a.piecesBetween k hk ps h).length = ps.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: rest, h => by
    rw [piecesBetween, List.length_cons, length_piecesBetween a k hk (q :: rest)]
    simp

/-- Piece `i` lies between the division points `i` and `i + 1`. -/
theorem getElem_piecesBetween (a : NDArray α) (k : Nat) (hk : k < a.ndim) :
    ∀ (ps : List Nat) (h : ∀ p ∈ ps, p ≤ a.shape.getD k 0) (i : Nat)
      (hi : i < (a.piecesBetween k hk ps h).length),
      (a.piecesBetween k hk ps h)[i] =
        a.sliceAxis k hk (ps[i]'(by simp at hi; lia)) (ps[i + 1]'(by simp at hi; lia) -
          ps[i]'(by simp at hi; lia)) (by
            have hx : i + 1 < ps.length := by simp at hi; lia
            have h1 := h _ (List.getElem_mem hx)
            have h0 := h _ (List.getElem_mem (show i < ps.length by lia))
            lia)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | p :: q :: rest, h, 0, _ => rfl
  | p :: q :: rest, h, i + 1, hi =>
    getElem_piecesBetween a k hk (q :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx)) i
      (by simp at hi ⊢; lia)

/-- `array_split` into `s > 0` sections: the pieces between NumPy's division points. -/
theorem arraySplit?_count (a : NDArray α) {s : Nat} {axis : Int} {k : Nat}
    (h : normalizeAxis a.ndim axis = some k) (hs : 0 < s) :
    a.arraySplit? (.count s) axis =
      some (a.piecesBetween k (normalizeAxis_lt h) (sectionPoints (a.shape.getD k 0) s)
        sectionPoints_le) := by
  unfold arraySplit?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i k' h'
    have : k' = k := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [show s ≠ 0 by lia, ↓reduceIte]

/-- `array_split` at division points: the pieces between `0`, the clamped points, and the length. -/
theorem arraySplit?_points (a : NDArray α) {ps : List Int} {axis : Int} {k : Nat}
    (h : normalizeAxis a.ndim axis = some k) :
    a.arraySplit? (.points ps) axis =
      some (a.piecesBetween k (normalizeAxis_lt h) (splitBounds (a.shape.getD k 0) ps)
        splitBounds_le) := by
  unfold arraySplit?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i k' h'
    have : k' = k := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl

/-- `split` into sections is `array_split` when the number of sections divides the length. -/
theorem split?_count (a : NDArray α) {s : Nat} {axis : Int} {k : Nat}
    (h : normalizeAxis a.ndim axis = some k) :
    a.split? (.count s) axis =
      if 0 < s ∧ a.shape.getD k 0 % s = 0 then a.arraySplit? (.count s) axis else none := by
  unfold split?
  rw [h]

/-- `split` at division points is `array_split`. -/
theorem split?_points (a : NDArray α) (ps : List Int) (axis : Int) :
    a.split? (.points ps) axis = a.arraySplit? (.points ps) axis := by
  rfl

end NDArray

end Numeric
