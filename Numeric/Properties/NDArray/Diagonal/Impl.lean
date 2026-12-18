/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Diagonal.Impl
import all Numeric.NDArray.Diagonal.Impl
public import Numeric.ForLean.Nat
public import Numeric.AnyReduce
public import Numeric.NDArray.Search
public import Numeric.Properties.NDArray.Manipulation
import Numeric.Properties.NDArray.Search
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search

/-!
# Properties of `Numeric.NDArray.Diagonal.Impl`

The entries of the code of the diagonals, outer products and `argwhere`, which the `@[csimp]`
theorems of `Numeric.NDArray.Diagonal` use: the `getElem_*Impl` theorems, and the shape and the
entries of `diagonalImpl?` (`diagonalImpl?_spec`).
-/

public section

universe u v w

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem flatIndex_append_pair' {P : Shape} {n1 n2 : Nat} {jp : List Nat} {x y : Nat}
    (hl : jp.length = P.length) :
    flatIndex (P ++ [n1, n2]) (jp ++ [x, y]) = (flatIndex P jp * n1 + x) * n2 + y := by
  have e1 : P ++ [n1, n2] = (P ++ [n1]) ++ [n2] := by simp
  have e2 : jp ++ [x, y] = (jp ++ [x]) ++ [y] := by simp
  rw [e1, e2, flatIndex_append_singleton (by simp [hl]), flatIndex_append_singleton hl]

theorem shape_diagLastImpl (b : NDArray α) (P : Shape) (n1 n2 : Nat)
    (hs : b.shape = P ++ [n1, n2]) (offset : Int) :
    (b.diagLastImpl P n1 n2 hs offset).shape = P ++ [diagLength n1 n2 offset] := by
  rfl

theorem getElem_diagLastImpl (b : NDArray α) (P : Shape) (n1 n2 : Nat) (hs : b.shape = P ++ [n1, n2])
    (offset : Int) (jp : List Nat) (y : Nat)
    (h : InBounds (jp ++ [y]) (b.diagLastImpl P n1 n2 hs offset).shape) :
    (b.diagLastImpl P n1 n2 hs offset)[jp ++ [y]] =
      b[jp ++ [y + (diagStart offset).1, y + (diagStart offset).2]]'(hs ▸
        inBounds_diagLast_source (by rwa [shape_diagLastImpl] at h)) := by
  have h' : InBounds (jp ++ [y]) (P ++ [diagLength n1 n2 offset]) := by rwa [shape_diagLastImpl] at h
  have hl : jp.length = P.length := by
    have := h'.length_eq; simp at this; lia
  have hy : y < diagLength n1 n2 offset := by
    simpa [inBounds_iff] using h'.append_right hl
  have hL : 0 < diagLength n1 n2 offset := by lia
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [toArray, diagLastImpl, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  have e1 : flatIndex (P ++ [diagLength n1 n2 offset]) (jp ++ [y]) =
      flatIndex P jp * diagLength n1 n2 offset + y := flatIndex_append_singleton hl
  have e2 : flatIndex b.shape (jp ++ [y + (diagStart offset).1, y + (diagStart offset).2]) =
      (flatIndex P jp * n1 + (y + (diagStart offset).1)) * n2 + (y + (diagStart offset).2) := by
    rw [hs]; exact flatIndex_append_pair' hl
  have hdiv : (flatIndex P jp * diagLength n1 n2 offset + y) / diagLength n1 n2 offset =
      flatIndex P jp := by
    rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmod : (flatIndex P jp * diagLength n1 n2 offset + y) % diagLength n1 n2 offset = y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  simp only [e1, e2, hdiv, hmod]

/-- The shape and the entries of `diagonalImpl?`. -/
theorem diagonalImpl?_spec (a : NDArray α) {offset axis1 axis2 : Int} {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j)
    (hij : i ≠ j) :
    ∃ d, a.diagonalImpl? offset axis1 axis2 = some d ∧
      ∃ hd : d.shape = diagOtherShape a.shape i j ++
        [diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset],
      ∀ (jo : List Nat) (y : Nat) (hk : InBounds (jo ++ [y]) d.shape),
        d[jo ++ [y]] = a[diagSource a.shape.length i j jo (y + (diagStart offset).1)
          (y + (diagStart offset).2)]'(inBounds_diagSource (normalizeAxis_lt h1)
            (normalizeAxis_lt h2) hij (hd ▸ hk)) := by
  have hi := normalizeAxis_lt h1
  have hj := normalizeAxis_lt h2
  have hP := isPermutation_diagPerm hi hj hij
  have hfl : ((List.range a.ndim).filter (fun m => m != i && m != j)).length = a.ndim - 2 := by
    have := hP.length_eq
    simp only [diagPerm, List.length_append, List.length_cons, List.length_nil] at this
    lia
  unfold diagonalImpl?
  split
  · rename_i i' j' h1' h2'
    rw [h1] at h1'; rw [h2] at h2'
    cases h1'; cases h2'
    simp only [hij, ↓reduceDIte]
    split
    · rename_i hl
      have hj' : j = i + 1 := by lia
      subst hj'
      have hs : a.shape.length = i + 2 := hl.1.symm
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [shape_diagLastImpl, diagOtherShape_last hs]
      · intro jo y hk
        have hn : a.ndim = i + 2 := hs
        have hsrc : diagSource a.shape.length i (i + 1) jo (y + (diagStart offset).1)
            (y + (diagStart offset).2) =
            jo ++ [y + (diagStart offset).1, y + (diagStart offset).2] := by
          have hjl : jo.length = i := by
            have := hk.length_eq; simp [hs, shape_diagLastImpl] at this; lia
          rw [diagSource, hs, diagPerm_last, permuteSource_range (by simp [hjl])]
        rw [getElem_diagLastImpl]
        exact getElem_congr hsrc.symm _
    · refine ⟨_, rfl, ?_, ?_⟩
      · rw [shape_diagLastImpl, shape_permuteDims]
        congr 1
        have hfl' : ((List.range a.shape.length).filter (fun m => m != i && m != j)).length =
            a.shape.length - 2 := hfl
        simp only [permuteShape, diagPerm, List.map_append, ndim]
        rw [List.take_append_of_le_length (by simp [hfl']),
          List.take_of_length_le (by simp [hfl'])]
        rfl
      · intro jo y hk
        rw [getElem_diagLastImpl, getElem_permuteDims]
        rfl
  · rename_i hne
    exact absurd h2 (hne i j h1)

theorem shape_diagMatrixAuxImpl [Zero α] (v : NDArray α) (n : Nat) (hs : v.shape = [n]) (r0 c0 : Nat)
    (h0 : r0 = 0 ∨ c0 = 0) : (v.diagMatrixAuxImpl n hs r0 c0 h0).shape = [n + r0 + c0, n + r0 + c0] := by
  rfl

theorem getElem_diagMatrixAuxImpl [Zero α] (v : NDArray α) (n : Nat) (hs : v.shape = [n])
    (r0 c0 : Nat) (h0 : r0 = 0 ∨ c0 = 0) (r c : Nat)
    (h : InBounds [r, c] (v.diagMatrixAuxImpl n hs r0 c0 h0).shape) :
    (v.diagMatrixAuxImpl n hs r0 c0 h0)[[r, c]] =
      if hd : r0 ≤ r ∧ c0 ≤ c ∧ r - r0 = c - c0 then
        v[[c - c0]]'(by
          rw [hs]
          have h' := inBounds_pair_iff.1 (by rwa [shape_diagMatrixAuxImpl] at h)
          exact inBounds_single_iff.2 (diagMatrixAux_lt h'.1 h'.2 h0 hd))
      else 0 := by
  have h' := inBounds_pair_iff.1 (by rwa [shape_diagMatrixAuxImpl] at h)
  rw [getElem_eq_toArray]
  simp only [toArray, diagMatrixAuxImpl, Storage.toArray_ofFn2, Array.getElem_ofFn,
    Storage.get_eq']
  have hf : flatIndex [n + r0 + c0, n + r0 + c0] [r, c] = r * (n + r0 + c0) + c := by
    simp [flatIndex]
  have hm : 0 < n + r0 + c0 := by lia
  have hdiv : (r * (n + r0 + c0) + c) / (n + r0 + c0) = r := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h'.2, Nat.add_zero]
  have hmod : (r * (n + r0 + c0) + c) % (n + r0 + c0) = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]
  simp only [hf, hdiv, hmod]
  split
  · rw [getElem_eq_toArray]
    have hf : flatIndex v.shape [c - c0] = c - c0 := by
      rw [hs]; simp [flatIndex]
    simp only [toArray, hf]
  · rfl

theorem shape_outerWithImpl {β : Type v} {γ : Type w} [Storage β] [Storage γ] (f : α → β → γ)
    (a : NDArray α) (b : NDArray β) : (outerWithImpl f a b).shape = [a.shape.size, b.shape.size] := by
  rfl

theorem getElem_outerWithImpl {β : Type v} {γ : Type w} [Storage β] [Storage γ]
    (f : α → β → γ) (a : NDArray α) (b : NDArray β) (i j : Nat)
    (h : InBounds [i, j] (outerWithImpl f a b).shape) :
    (outerWithImpl f a b)[[i, j]] =
      f (a.toArray[i]'(by
          have := inBounds_pair_iff.1 (by rwa [shape_outerWithImpl] at h)
          simpa using this.1))
        (b.toArray[j]'(by
          have := inBounds_pair_iff.1 (by rwa [shape_outerWithImpl] at h)
          simpa using this.2)) := by
  have h' := inBounds_pair_iff.1 (by rwa [shape_outerWithImpl] at h)
  rw [getElem_eq_toArray]
  simp only [toArray, outerWithImpl, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  have hf : flatIndex [a.shape.size, b.shape.size] [i, j] = i * b.shape.size + j := by
    simp [flatIndex]
  have hm : 0 < b.shape.size := by lia
  simp only [hf, Nat.mul_comm i, Nat.mul_add_div hm, Nat.div_eq_of_lt h'.2, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]

theorem size_positions (p : α → Bool) (a : NDArray α) :
    (Storage.positions p a.buf).size = (nonzeroIndicesBy p a).length := by
  rw [← Array.length_toList, toList_positions, nonzeroIndicesBy, List.length_map, List.length_map]
  rfl

theorem shape_argwhereByImpl (p : α → Bool) (a : NDArray α) :
    (argwhereByImpl p a).shape = [(nonzeroIndicesBy p a).length, a.ndim] := by
  simp only [argwhereByImpl, size_positions]

theorem getElem_argwhereByImpl (p : α → Bool) (a : NDArray α) (r d : Nat)
    (h : InBounds [r, d] (argwhereByImpl p a).shape) :
    (argwhereByImpl p a)[[r, d]] =
      ((nonzeroIndicesBy p a)[r]'(by
        exact (inBounds_pair_iff.1 (by rwa [shape_argwhereByImpl] at h)).1)).getD d 0 := by
  have h' := inBounds_pair_iff.1 (by rwa [shape_argwhereByImpl] at h)
  have hd : d < a.shape.length := h'.2
  have hn : 0 < a.ndim := by have := h'.2; lia
  have hr : r < (Storage.positions p a.buf).size := by rw [size_positions]; exact h'.1
  rw [getElem_eq_toArray]
  have hf : flatIndex (argwhereByImpl p a).shape [r, d] = r * a.ndim + d := by
    rw [shape_argwhereByImpl]; simp [flatIndex]
  simp only [hf]
  simp only [toArray, argwhereByImpl, Storage.toArray_ofFn2, Array.getElem_ofFn]
  simp only [Nat.mul_comm r, Nat.mul_add_div hn, Nat.div_eq_of_lt h'.2, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]
  have e : ((Storage.positions p a.buf).map fun k =>
      k / Shape.size (a.shape.drop (d + 1)) % a.shape.getD d 0) =
      ((nonzeroIndicesBy p a).map (·.getD d 0)).toArray := by
    apply Array.toList_inj.1
    rw [Array.toList_map, toList_positions, List.toList_toArray, nonzeroIndicesBy, List.map_map,
      List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx' := (List.mem_zipIdx' (List.mem_filter.1 hx).1).1
    have hx'' : x.2 < Shape.size a.shape := by
      have := a.size_toArray; simp only [toArray] at this; simpa [this] using hx'
    simp only [Function.comp, getD_unflattenIndex hd hx'']
  have e' := congrArg (·[r]?) e
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hr, Option.map_some,
    List.getElem?_toArray, List.getElem?_map] at e'
  rw [List.getElem?_eq_getElem (by rw [← size_positions]; exact hr), Option.map_some,
    Option.some.injEq] at e'
  rw [← e']
  congr 1
  · simp [ndim, List.getElem?_range hd]
  · simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hd]

end NDArray

end Numeric
