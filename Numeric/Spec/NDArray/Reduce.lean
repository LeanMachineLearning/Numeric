/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Reduce
import all Numeric.NDArray.Reduce
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Reduce`

The theorems about the definitions of `Numeric.NDArray.Reduce`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Reduce`.
-/

public section


universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

@[simp] theorem shape_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) : (a.fiber m hm j hj).shape = reducedShape m a.shape := by
  simp [fiber]

@[simp] theorem getElem_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) (k : List Nat)
    (hk : InBounds k (a.fiber m hm j hj).shape) :
    (a.fiber m hm j hj)[k] = a[interleave m j k]'(inBounds_interleave hm hj (by simpa using hk)) :=
  getElem_gatherCert ..

theorem keptShape_all_true : {m : List Bool} → {s : Shape} → m.all id = true → keptShape m s = []
  | [], _, _ => by simp [keptShape]
  | true :: m, _ :: s, h => by simp only [keptShape]; exact keptShape_all_true (by simpa using h)
  | true :: _, [], _ => by simp [keptShape]
  | false :: _, _, h => by simp at h

theorem reducedShape_all_true : {m : List Bool} → {s : Shape} → m.length = s.length →
    m.all id = true → reducedShape m s = s
  | [], [], _, _ => rfl
  | true :: m, _ :: s, hl, h => by
    simp only [reducedShape, List.cons.injEq, true_and]
    exact reducedShape_all_true (by simpa using hl) (by simpa using h)
  | false :: _, _, _, h => by simp at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem interleave_all_true : {m : List Bool} → {k : List Nat} → m.all id = true →
    k.length = m.length → interleave m [] k = k
  | [], [], _, _ => rfl
  | true :: m, k :: ks, h, hl => by
    simp only [interleave, List.cons.injEq, true_and]
    exact interleave_all_true (by simpa using h) (by simpa using hl)
  | false :: _, _, h, _ => by simp at h
  | true :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, hl => by simp at hl

/-- When every axis is reduced, the fiber of the only output index is the array itself. -/
theorem fiber_all_true (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (h : m.all id = true)
    (hj : InBounds [] (keptShape m a.shape)) : a.fiber m hm [] hj = a := by
  refine NDArray.ext (by rw [shape_fiber]; exact reducedShape_all_true hm h) fun k hk hk' => ?_
  rw [getElem_fiber]
  exact getElem_congr (interleave_all_true h (by rw [hk'.length_eq, hm]; rfl)) _

theorem fiber_congr (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) {j j' : List Nat}
    (h : j = j') (hj : InBounds j (keptShape m a.shape)) :
    a.fiber m hm j hj = a.fiber m hm j' (h ▸ hj) := by
  subst h; rfl

@[simp] theorem shape_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.reduce φ m hm keepdims).shape = reduceShape m a.shape keepdims := by
  unfold reduce
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp [scalar, full, reduceShape, h.2, keptShape_all_true h.1]
  · rfl

/-- The entry of a reduction at `j` is `φ` of the fiber of `j`. -/
theorem getElem_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduce φ m hm keepdims).shape) :
    (a.reduce φ m hm keepdims)[j] =
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept (by rwa [shape_reduce] at hj))) := by
  have hj' : InBounds j (reduceShape m a.shape keepdims) := by rwa [shape_reduce] at hj
  by_cases h : (m.all id && !keepdims) = true
  · have e : a.reduce φ m hm keepdims = scalar (φ a) := by
      unfold reduce; simp only [h, ↓reduceIte]
    rw [getElem_of_eq e, getElem_scalar]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have hk : reduceKept m keepdims j = [] := by
      have := (inBounds_reduceKept hj').length_eq
      rw [keptShape_all_true h.1] at this
      exact List.eq_nil_of_length_eq_zero this
    rw [fiber_congr a m hm hk, fiber_all_true a m hm h.1]
  · have e : a.reduce φ m hm keepdims = ofFn (reduceShape m a.shape keepdims) fun j hj =>
        φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)) := by
      unfold reduce; simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [getElem_of_eq e, getElem_ofFn]

/-- `reduceAxes` is `reduce` with the mask of the axes. -/
theorem reduceAxes_eq (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.reduceAxes φ axis keepdims = a.reduce φ m (length_axisMask h) keepdims := by
  unfold reduceAxes
  split
  · rename_i m' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem axisMask_none (n : Nat) : axisMask n none = some (List.replicate n true) := by rfl

/-- A reduction over all axes, without `keepdims`, is the 0-dimensional array of `φ a`. -/
theorem reduceAxes_none (φ : NDArray α → β) (a : NDArray α) :
    a.reduceAxes φ none false = scalar (φ a) := by
  rw [reduceAxes_eq φ a (axisMask_none a.ndim)]
  unfold reduce
  simp [List.all_replicate]

theorem reduceFold_eq (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFold op init m hm keepdims = a.reduce (·.foldl op init) m hm keepdims := by
  unfold reduceFold reduce
  split
  · rfl
  · congr 1
    funext j hj
    rw [foldAffine_eq]
    rfl

theorem reduceAxesFold_eq (op : β → α → β) (init : β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) :
    a.reduceAxesFold op init axis keepdims = a.reduceAxes (·.foldl op init) axis keepdims := by
  unfold reduceAxesFold reduceAxes
  split
  · rw [reduceFold_eq]
  · rfl

theorem sum_eq_reduceAxes [Add α] [Zero α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.sum axis keepdims = a.reduceAxes (·.foldl (· + ·) 0) axis keepdims :=
  reduceAxesFold_eq ..

theorem prod_eq_reduceAxes [Mul α] [One α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.prod axis keepdims = a.reduceAxes (·.foldl (· * ·) 1) axis keepdims :=
  reduceAxesFold_eq ..

end NDArray

end Numeric
