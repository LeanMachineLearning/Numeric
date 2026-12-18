/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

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
# Indices of advanced indexing

The definitions that the specifications of `Numeric.NDArray.AdvancedIndex` and their code
(`Numeric.NDArray.AdvancedIndex.Impl`) share: indices counted from the end when negative
(`wrapIndex`), index arrays whose entries are valid along an axis (`IndicesIn`), the shape of `take`
(`takeShape`), and the bounds of the multi-indices that `take`, `takeAlongAxis` and `maskIndex` read.
-/

public section

universe u v

namespace Numeric

open Shape

/-- An index along an axis of length `n`, possibly negative and then counted from the end. -/
@[expose, inline] def wrapIndex (n : Nat) (x : Int) : Nat := (if x < 0 then x + n else x).toNat

theorem wrapIndex_lt {n : Nat} {x : Int} (h1 : -(n : Int) ≤ x) (h2 : x < n) : wrapIndex n x < n := by
  unfold wrapIndex
  split <;> lia

/-- The entries of `ind` are valid indices along an axis of length `n`: `-n ≤ x < n`. -/
@[expose] def IndicesIn (ind : NDArray Int) (n : Nat) : Prop := ∀ x ∈ ind.toList, -(n : Int) ≤ x ∧ x < n

theorem IndicesIn.wrapIndex_lt {ind : NDArray Int} {n : Nat} (h : IndicesIn ind n) {i : List Nat}
    (hi : InBounds i ind.shape) : wrapIndex n ind[i] < n := by
  have hmem : ind[i] ∈ ind.toList := by
    rw [NDArray.getElem_eq_toArray]
    simp [NDArray.toList]
  exact Numeric.wrapIndex_lt (h _ hmem).1 (h _ hmem).2

theorem InBounds.take_of_append {j : List Nat} {s t : Shape} (h : InBounds j (s ++ t)) :
    InBounds (j.take s.length) s := by
  have hl : s.length ≤ j.length := by rw [h.length_eq]; simp
  rw [← List.take_append_drop s.length j] at h
  exact h.append_left (by simp; lia)

theorem InBounds.drop_of_append {j : List Nat} {s t : Shape} (h : InBounds j (s ++ t)) :
    InBounds (j.drop s.length) t := by
  have hl : s.length ≤ j.length := by rw [h.length_eq]; simp
  rw [← List.take_append_drop s.length j] at h
  exact h.append_right (by simp; lia)

/-- The shape of `take`: the axes of `s` before `axis`, the axes of the indices `t`, then the axes of
`s` after `axis`. -/
@[expose] def takeShape (s t : Shape) (axis : Nat) : Shape := s.take axis ++ (t ++ s.drop (axis + 1))

theorem takeShape_parts {s t : Shape} {axis : Nat} (hax : axis < s.length) {j : List Nat}
    (hj : InBounds j (takeShape s t axis)) :
    InBounds (j.take axis) (s.take axis) ∧ InBounds ((j.drop axis).take t.length) t ∧
      InBounds (j.drop (axis + t.length)) (s.drop (axis + 1)) := by
  have hlen : (s.take axis).length = axis := by simp; lia
  have h1 := hj.take_of_append
  have h2 := hj.drop_of_append
  rw [hlen] at h1 h2
  refine ⟨h1, h2.take_of_append, ?_⟩
  have := h2.drop_of_append
  rwa [List.drop_drop] at this

namespace NDArray

variable {α : Type u} [Storage α]

theorem take_inBounds {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) {j : List Nat} (hj : InBounds j (takeShape a.shape ind.shape axis))
    (hm : InBounds ((j.drop axis).take ind.ndim) ind.shape) :
    InBounds (j.take axis ++ wrapIndex (a.shape.getD axis 0) ind[(j.drop axis).take ind.ndim] ::
      j.drop (axis + ind.ndim)) a.shape := by
  have hax' : axis < a.shape.length := hax
  obtain ⟨h1, -, h3⟩ := takeShape_parts hax' hj
  have hw := h.wrapIndex_lt hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some] at hw ⊢
  conv => rhs; rw [← List.take_append_getElem_cons_drop a.shape hax']
  exact inBounds_append h1 ⟨hw, h3⟩

end NDArray

theorem BroadcastCompat.set : {s t : Shape} → BroadcastCompat s t → (k x : Nat) →
    BroadcastCompat (s.set k x) (t.set k x)
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, h, 0, _ => ⟨Or.inl rfl, h.2⟩
  | _ :: _, _ :: _, h, k + 1, x => ⟨h.1, BroadcastCompat.set h.2 k x⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

namespace NDArray

variable {α : Type u} [Storage α]

theorem takeAlongAxis_inBounds_ind {ind : NDArray Int} {axis : Nat} {r : Shape}
    (hi : BroadcastCompat (ind.shape.set axis 1) r) (hax : axis < ind.ndim) {j : List Nat}
    (hj : InBounds j (r.set axis (ind.shape.getD axis 0))) :
    InBounds (broadcastIndexAux ind.shape j) ind.shape := by
  have hax' : axis < ind.shape.length := hax
  have := hi.set axis (ind.shape.getD axis 0)
  rw [List.set_set, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some,
    List.set_getElem_self] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some] at hj
  exact inBounds_broadcastIndexAux this hj

theorem takeAlongAxis_axis_lt {a : NDArray α} {ind : NDArray Int} {axis : Nat} {r : Shape}
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) : axis < ind.ndim := by
  have h1 := ha.length_eq
  have h2 := hi.length_eq
  simp only [List.length_set] at h1 h2
  simp only [ndim] at hax ⊢
  lia

theorem takeAlongAxis_inBounds {a : NDArray α} {ind : NDArray Int} {axis : Nat} {r : Shape}
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) {j : List Nat}
    (hj : InBounds j (r.set axis (ind.shape.getD axis 0))) :
    InBounds ((broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
      (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
        (takeAlongAxis_axis_lt ha hi hax) hj)))) a.shape := by
  have hax' : axis < a.shape.length := hax
  have hj0 : InBounds (j.set axis 0) (r.set axis 1) := hj.set_set (by decide)
  have hc := ha.set axis 1
  rw [List.set_set] at hc
  have hb := inBounds_broadcastIndexAux hc hj0
  have hw := h.wrapIndex_lt (takeAlongAxis_inBounds_ind hi
    (takeAlongAxis_axis_lt ha hi hax) hj)
  have e : a.shape.set axis (a.shape.getD axis 0) = a.shape := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some,
      List.set_getElem_self]
  have := hb.set_set hw
  rwa [e] at this

theorem maskIndex_inBounds {a : NDArray α} {mask : NDArray Bool}
    (h : a.shape.take mask.ndim = mask.shape) {j : List Nat}
    (hj : InBounds j ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)) :
    InBounds ((nonzeroIndicesBy id mask)[j.headD 0]'(by
        match j, hj with
        | _ :: _, hj => exact hj.1) ++ j.tail) a.shape := by
  match j, hj with
  | k :: rest, hj =>
    have hm := List.getElem_mem (l := nonzeroIndicesBy id mask) hj.1
    obtain ⟨hin, -⟩ := (mem_nonzeroIndicesBy id mask).1 hm
    rw [← h] at hin
    rw [← List.take_append_drop mask.ndim a.shape]
    exact inBounds_append hin hj.2

end NDArray

end Numeric
