/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Utility
import all Numeric.NDArray.Utility
public import Numeric.Spec.NDArray.Join
public import Numeric.Spec.NDArray.Elementwise

/-!
# Properties of `Numeric.NDArray.Utility`

The theorems about the definitions of `Numeric.NDArray.Utility`: the shapes and the entries of
their results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Utility`.
## Main theorems

* `getElem_diffStep`: the entry at `j` is `f` of the entries of `a` at the positions `j[ax] + 1` and
  `j[ax]` along the axis; `diffIter_succ`, `shape_diffIter`: `n` steps, in that order.
* `diffWith?_eq`, `diffWith?_eq_concat`, `isSome_diffWith?`, `diff!_eq`: NumPy's `diff`.
* `getElem_getElem_broadcastArrays`, `isSome_broadcastArrays?`, `broadcastArrays!_eq_broadcastArrays`:
  each array broadcast to the common shape.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### Differences -/

@[simp] theorem shape_diffStep (f : α → α → α) (a : NDArray α) (ax : Nat) (hax : ax < a.shape.length) :
    (diffStep f a ax hax).shape = a.shape.set ax (a.shape[ax]'hax - 1) := by rfl

theorem diffStep_getD_lt {a : NDArray α} {ax : Nat} (hax : ax < a.shape.length) {j : List Nat}
    (hj : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1))) :
    j.getD ax 0 + 1 < a.shape[ax]'hax := by
  have := hj.getD_lt (k := ax) (by rw [List.length_set]; exact hax)
  simp only [List.getElem_set_self] at this
  lia

theorem diffStep_inBounds_succ {a : NDArray α} {ax : Nat} (hax : ax < a.shape.length) {j : List Nat}
    (hj : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1))) :
    InBounds (j.set ax (j.getD ax 0 + 1)) a.shape := by
  have := hj.set_set (k := ax) (n := a.shape[ax]'hax) (diffStep_getD_lt hax hj)
  simpa only [List.set_getElem_self] using this

theorem diffStep_inBounds {a : NDArray α} {ax : Nat} (hax : ax < a.shape.length) {j : List Nat}
    (hj : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1))) : InBounds j a.shape := by
  have hjl : j.length = a.shape.length := by rw [hj.length_eq, List.length_set]
  have := hj.set_set (k := ax) (x := j.getD ax 0) (n := a.shape[ax]'hax)
    (by have := diffStep_getD_lt hax hj; lia)
  simpa only [List.set_getElem_self, ← List.getElem_eq_getD (h := show ax < j.length by rw [hjl]; exact hax) 0]
    using this

/-- The entry of `diffStep f a ax` at `j` is `f` of the entries of `a` at the positions `j[ax] + 1`
and `j[ax]` along `ax`. -/
theorem getElem_diffStep (f : α → α → α) (a : NDArray α) (ax : Nat) (hax : ax < a.shape.length)
    (j : List Nat) (hj : InBounds j (diffStep f a ax hax).shape) :
    (diffStep f a ax hax)[j] =
      f (a[j.set ax (j.getD ax 0 + 1)]'(diffStep_inBounds_succ hax (by simpa using hj)))
        (a[j]'(diffStep_inBounds hax (by simpa using hj))) := by
  have hj' : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1)) := hj
  have hax' : ax < a.shape.length := hax
  have hjl : j.length = a.shape.length := by rw [hj'.length_eq, List.length_set]
  have haxj : ax < j.length := by rw [hjl]; exact hax
  obtain ⟨-, hb⟩ := hj'.take_drop_of_set hax'
  have hx := diffStep_getD_lt hax hj'
  have hr := flatIndex_lt hb
  have hout : flatIndex (a.shape.set ax (a.shape[ax] - 1)) j =
      flatIndex (a.shape.take ax) (j.take ax) * ((a.shape[ax] - 1) *
        Shape.size (a.shape.drop (ax + 1))) + (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    conv => lhs; rw [← List.set_getElem_self haxj]
    rw [flatIndex_set_set hax' hjl, ← List.getElem_eq_getD (h := haxj) 0, Nat.add_assoc]
  have hsucc : flatIndex a.shape (j.set ax (j.getD ax 0 + 1)) =
      flatIndex (a.shape.take ax) (j.take ax) * (a.shape[ax] * Shape.size (a.shape.drop (ax + 1))) +
        Shape.size (a.shape.drop (ax + 1)) + (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    have := flatIndex_set_set hax' hjl (a.shape[ax]) (j.getD ax 0 + 1)
    simp only [List.set_getElem_self] at this
    rw [this, Nat.succ_mul]
    lia
  have hself : flatIndex a.shape j =
      flatIndex (a.shape.take ax) (j.take ax) * (a.shape[ax] * Shape.size (a.shape.drop (ax + 1))) +
        (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    have := flatIndex_set_set hax' hjl (a.shape[ax]) (j.getD ax 0)
    simp only [List.set_getElem_self, ← List.getElem_eq_getD (h := haxj) 0] at this
    rw [this, ← List.getElem_eq_getD (h := haxj) 0, Nat.add_assoc]
  have hm : j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
      flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1)) <
      (a.shape[ax] - 1) * Shape.size (a.shape.drop (ax + 1)) := by
    have : (j.getD ax 0 + 1) * Shape.size (a.shape.drop (ax + 1)) ≤
        (a.shape[ax] - 1) * Shape.size (a.shape.drop (ax + 1)) :=
      Nat.mul_le_mul_right _ (by lia)
    rw [Nat.succ_mul] at this
    lia
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := a)]
  simp only [toArray, diffStep, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · apply getElem_congr_idx
    rw [hsucc, hout, Nat.mul_add_div_of_lt hm, Nat.mul_add_mod_of_lt hm]
  · apply getElem_congr_idx
    rw [hself, hout, Nat.mul_add_div_of_lt hm, Nat.mul_add_mod_of_lt hm]

theorem diffIter_zero (f : α → α → α) (a : NDArray α) (ax : Nat) (hax : ax < a.shape.length) :
    diffIter f 0 a ax hax = a := by rfl

/-- `n + 1` steps of differences are a step followed by `n` steps. -/
theorem diffIter_succ (f : α → α → α) (n : Nat) (a : NDArray α) (ax : Nat) (hax : ax < a.shape.length) :
    diffIter f (n + 1) a ax hax =
      diffIter f n (diffStep f a ax hax) ax (by rw [length_shape_diffStep]; exact hax) := by rfl

/-- `n` steps of differences remove `n` entries along the axis, or all of them. -/
@[simp] theorem shape_diffIter (f : α → α → α) (n : Nat) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) : (diffIter f n a ax hax).shape = a.shape.set ax (a.shape[ax]'hax - n) := by
  induction n generalizing a with
  | zero => simp [diffIter]
  | succ n ih =>
    rw [diffIter_succ, ih]
    simp only [shape_diffStep, List.set_set, List.getElem_set_self]
    congr 1
    lia

theorem diffEdge_of_ndim_eq_zero {a b : NDArray α} {ax : Nat} (h : b.ndim = 0) :
    diffEdge a ax b = b.broadcastTo (a.shape.set ax 1) (by
      rw [List.length_eq_zero_iff.1 h]; exact broadcastsTo_nil _) := by
  simp only [diffEdge, h, ↓reduceDIte]

theorem diffEdge_of_ndim_ne_zero {a b : NDArray α} {ax : Nat} (h : b.ndim ≠ 0) :
    diffEdge a ax b = b := by
  simp only [diffEdge, h, ↓reduceDIte]

theorem diffParts_eq (a : NDArray α) (ax : Nat) (prepend append : Option (NDArray α)) :
    diffParts a ax prepend append =
      (prepend.map (diffEdge a ax)).toList ++ a :: (append.map (diffEdge a ax)).toList := by
  rfl

theorem diffWith?_zero (f : α → α → α) (a : NDArray α) (axis : Int)
    (prepend append : Option (NDArray α)) : diffWith? f a 0 axis prepend append = some a := by
  simp [diffWith?]

/-- Without `prepend` and `append`, `diffWith?` applies `n` steps of differences along the
normalized axis. -/
theorem diffWith?_eq {f : α → α → α} {a : NDArray α} {n : Nat} {axis : Int} {ax : Nat}
    (hn : n ≠ 0) (h : normalizeAxis a.ndim axis = some ax) :
    diffWith? f a n axis none none = some (diffIter f n a ax (normalizeAxis_lt h)) := by
  unfold diffWith?
  simp only [hn, ↓reduceIte]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i ax' h'
    rw [h] at h'
    cases h'
    simp

/-- With `prepend` or `append`, `diffWith?` applies `n` steps of differences to the concatenation
of `prepend`, `a` and `append` along the normalized axis. -/
theorem diffWith?_eq_concat {f : α → α → α} {a : NDArray α} {n : Nat} {axis : Int} {ax : Nat}
    {prepend append : Option (NDArray α)} (hn : n ≠ 0) (h : normalizeAxis a.ndim axis = some ax)
    (hpa : prepend.isSome ∨ append.isSome)
    (hc : ConcatCompat (shapes (diffParts a ax prepend append)) ax) :
    diffWith? f a n axis prepend append =
      some (diffIter f n (concat _ ax hc) ax (lt_ndim_concat hc)) := by
  unfold diffWith?
  simp only [hn, ↓reduceIte]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i ax' h'
    rw [h] at h'
    cases h'
    have hp : (prepend.isNone && append.isNone) = false := by
      rcases hpa with hp | hp <;> simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hp ⊢ <;>
        simp [hp]
    simp only [hp, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]

/-- `diffWith?` fails for `n ≠ 0` and an axis out of range, as for 0-dimensional arrays. -/
theorem diffWith?_eq_none {f : α → α → α} {a : NDArray α} {n : Nat} {axis : Int}
    {prepend append : Option (NDArray α)} (hn : n ≠ 0) (h : normalizeAxis a.ndim axis = none) :
    diffWith? f a n axis prepend append = none := by
  unfold diffWith?
  simp only [hn, ↓reduceIte]
  split
  · rfl
  · rename_i ax' h'; rw [h] at h'; cases h'

theorem diff?_eq [Sub α] (a : NDArray α) (n : Nat) (axis : Int)
    (prepend append : Option (NDArray α)) :
    diff? a n axis prepend append = diffWith? (· - ·) a n axis prepend append := by rfl

/-- `diffWith?` succeeds exactly for `n = 0`, or for an axis of `a` along which `prepend` and
`append`, if any, can be concatenated with `a`. -/
theorem isSome_diffWith? (f : α → α → α) (a : NDArray α) (n : Nat) (axis : Int)
    (prepend append : Option (NDArray α)) :
    (diffWith? f a n axis prepend append).isSome ↔
      n = 0 ∨ ∃ ax, normalizeAxis a.ndim axis = some ax ∧
        ((prepend = none ∧ append = none) ∨ ConcatCompat (shapes (diffParts a ax prepend append)) ax) := by
  by_cases hn : n = 0
  · subst hn; simp [diffWith?_zero]
  · cases h : normalizeAxis a.ndim axis with
    | none => simp [diffWith?_eq_none hn h, hn]
    | some ax =>
      by_cases hp : prepend = none ∧ append = none
      · obtain ⟨rfl, rfl⟩ := hp
        simp [diffWith?_eq hn h]
      · have hpa : prepend.isSome ∨ append.isSome := by
          cases prepend <;> cases append <;> simp_all
        by_cases hc : ConcatCompat (shapes (diffParts a ax prepend append)) ax
        · simp [diffWith?_eq_concat hn h hpa hc, hc]
        · have : diffWith? f a n axis prepend append = none := by
            unfold diffWith?
            simp only [hn, ↓reduceIte]
            split
            · rfl
            · rename_i ax' h'
              rw [h] at h'
              cases h'
              have hp' : (prepend.isNone && append.isNone) = false := by
                cases prepend <;> cases append <;> simp_all
              simp only [hp', Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]
          simp [this, hn, hp, hc]

/-- `diff!` is `diff?` where it succeeds. -/
theorem diff!_eq [Sub α] {a b : NDArray α} {n : Nat} {axis : Int} {prepend append : Option (NDArray α)}
    (h : diff? a n axis prepend append = some b) : diff! a n axis prepend append = b := by
  simp [diff!, h]

/-! ### Broadcasting several arrays -/

@[simp] theorem length_broadcastArrays (as : List (NDArray α)) (r : Shape)
    (h : broadcastShapesList (shapes as) = some r) : (broadcastArrays as r h).length = as.length := by
  simp [broadcastArrays]

theorem broadcastArrays_broadcastsTo {as : List (NDArray α)} {r : Shape}
    (h : broadcastShapesList (shapes as) = some r) {k : Nat} (hk : k < as.length) :
    BroadcastsTo (as[k]).shape r :=
  broadcastsTo_of_broadcastShapesList h _ (List.mem_map_of_mem (List.getElem_mem hk))

/-- The arrays of `broadcastArrays as r` all have the shape `r`. -/
@[simp] theorem shape_getElem_broadcastArrays (as : List (NDArray α)) (r : Shape)
    (h : broadcastShapesList (shapes as) = some r) (k : Nat)
    (hk : k < (broadcastArrays as r h).length) : ((broadcastArrays as r h)[k]).shape = r := by
  simp [broadcastArrays]

/-- The array `k` of `broadcastArrays as r` is the array `k` of `as` broadcast to `r`. -/
theorem getElem_getElem_broadcastArrays (as : List (NDArray α)) (r : Shape)
    (h : broadcastShapesList (shapes as) = some r) (k : Nat)
    (hk : k < (broadcastArrays as r h).length) (j : List Nat)
    (hj : InBounds j ((broadcastArrays as r h)[k]).shape) :
    (broadcastArrays as r h)[k][j] =
      (as[k]'(by simpa using hk))[broadcastIndex (as[k]'(by simpa using hk)).shape j]'(
        inBounds_broadcastIndex (broadcastArrays_broadcastsTo h (by simpa using hk))
          (by simpa using hj)) := by
  simp only [broadcastArrays, List.getElem_ofFn]
  rw [getElem_broadcastIfNeeded]
  rfl

theorem broadcastArrays?_eq {as : List (NDArray α)} {r : Shape}
    (h : broadcastShapesList (shapes as) = some r) :
    broadcastArrays? as = some (broadcastArrays as r h) := by
  unfold broadcastArrays?
  split
  · rename_i r' h'
    have e : r' = r := by rw [h] at h'; exact (Option.some.inj h').symm
    subst e
    rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem broadcastArrays?_eq_none {as : List (NDArray α)}
    (h : broadcastShapesList (shapes as) = none) : broadcastArrays? as = none := by
  unfold broadcastArrays?
  split
  · rename_i r' h'; rw [h] at h'; cases h'
  · rfl

/-- `broadcastArrays?` succeeds exactly when the shapes broadcast together. -/
theorem isSome_broadcastArrays? (as : List (NDArray α)) :
    (broadcastArrays? as).isSome ↔ (broadcastShapesList (shapes as)).isSome := by
  cases h : broadcastShapesList (shapes as) with
  | none => simp [broadcastArrays?_eq_none h]
  | some r => simp [broadcastArrays?_eq h]

/-- `broadcastArrays!` is `broadcastArrays?` where it succeeds. -/
theorem broadcastArrays!_eq {as bs : List (NDArray α)} (h : broadcastArrays? as = some bs) :
    broadcastArrays! as = bs := by
  simp [broadcastArrays!, h]

/-- When the shapes broadcast together to `r`, `broadcastArrays!` broadcasts each array to `r`. -/
theorem broadcastArrays!_eq_broadcastArrays {as : List (NDArray α)} {r : Shape}
    (h : broadcastShapesList (shapes as) = some r) : broadcastArrays! as = broadcastArrays as r h :=
  broadcastArrays!_eq (broadcastArrays?_eq h)

end NDArray

end Numeric
