/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Join
public import Numeric.Properties.NDArray.Join
public import Numeric.NDArray.Utility.Defs

/-!
# The code of `diffStep` and `diffWith?`

`diffStepImpl` computes `NDArray.diffStep` (`Numeric.NDArray.Utility`, where the `@[csimp]` theorem
`diffStep_eq_diffStepImpl` substitutes it) slab by slab: each slab of the axes from `ax` on is a
contiguous block of the input. Its entries are in `Numeric.Properties.NDArray.Utility.Impl`.
`diffIterImpl` applies it `n` times, as `diffIter` applies `diffStep`, and `diffWithImpl?` computes
`diffWith?`, skipping the concatenation when there is nothing to concatenate
(`diffWith?_eq_diffWithImpl?`).

The bounds `diffStep_inBounds_succ` and `diffStep_inBounds` of the indices that `diffStep` reads are
here too, below the specification, which uses them, and the theorem giving the entries of the code.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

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

/-- `diffStep`, computed slab by slab: each slab of the axes from `ax` on is a contiguous block of
the input. -/
@[specialize] def diffStepImpl (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) : NDArray α :=
  let L := a.shape[ax]'hax
  let B := Shape.size (a.shape.drop (ax + 1))
  let P := Shape.size (a.shape.take ax)
  have hsize : Storage.size a.buf = P * (L * B) := by
    rw [a.size_buf]; exact (size_take_mul_drop hax).symm
  { shape := a.shape.set ax (L - 1)
    buf := Storage.ofFn2 P ((L - 1) * B)
      (fun o ho => (⟨o * (L * B), fun _ hm => hsize ▸ Nat.mul_mul_add_add_lt_mul_mul ho hm⟩ :
        {p : Nat // ∀ m < (L - 1) * B, p + B + m < Storage.size a.buf}))
      (fun p m hm => f (Storage.get a.buf (p.1 + B + m) (p.2 m hm))
        (Storage.get a.buf (p.1 + m) (by have := p.2 m hm; lia)))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_set_of_lt hax] }

theorem length_shape_diffStepImpl (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) : (diffStepImpl f a ax hax).shape.length = a.shape.length := by
  simp [diffStepImpl]

/-- `n` steps of the code `diffStepImpl` along the axis `ax`: the code of `NDArray.diffIter`
(`diffIter_eq_diffIterImpl`). -/
@[specialize] def diffIterImpl (f : α → α → α) :
    (n : Nat) → (a : NDArray α) → (ax : Nat) → ax < a.shape.length → NDArray α
  | 0, a, _, _ => a
  | n + 1, a, ax, hax =>
    diffIterImpl f n (diffStepImpl f a ax hax) ax (by rw [length_shape_diffStepImpl]; exact hax)

/-- `diffWith?`, without the concatenation when there is no `prepend` and no `append`. -/
@[specialize] def diffWithImpl? (f : α → α → α) (a : NDArray α) (n : Nat := 1)
    (axis : Int := -1) (prepend append : Option (NDArray α) := none) : Option (NDArray α) :=
  if n = 0 then some a
  else
    match h : normalizeAxis a.ndim axis with
    | none => none
    | some ax =>
      if prepend.isNone && append.isNone then some (diffIterImpl f n a ax (normalizeAxis_lt h))
      else if hc : ConcatCompat (shapes (diffParts a ax prepend append)) ax then
        some (diffIterImpl f n (concat _ ax hc) ax (lt_ndim_concat hc))
      else none

end NDArray

end Numeric
