/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
import all Numeric.NDArray.Join
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.Spec.NDArray.Reduce
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Join`

The theorems about the definitions of `Numeric.NDArray.Join`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Join`.
-/

public section


universe u

namespace Numeric

open Shape

/-- Replacing a coordinate is removing it and inserting the new one. -/
theorem eraseIdx_insertIdx_eq_set {β : Type u} {j : List β} {axis : Nat} (h : axis < j.length) (x : β) :
    (j.eraseIdx axis).insertIdx axis x = j.set axis x := by
  apply List.ext_getElem
  · simp [List.length_insertIdx, List.length_eraseIdx_of_lt h]; lia
  · intro k h1 h2
    simp only [List.getElem_insertIdx, List.getElem_eraseIdx, List.getElem_set]
    split
    · split
      · lia
      · rfl
    · split
      · rename_i h3 h4; simp only [h4, ↓reduceIte]
      · split
        · lia
        · split
          · lia
          · congr 1; lia

/-- Position `i` of the concatenation is position `(locate ns i).2` of piece `(locate ns i).1`. -/
theorem locate_spec : {ns : List Nat} → {i : Nat} → i < ns.sum →
    (ns.take (locate ns i).1).sum + (locate ns i).2 = i
  | [], _, h => by simp at h
  | n :: ns, i, h => by
    by_cases hi : i < n
    · simp [locate, hi]
    · simp only [locate, hi, ↓reduceIte, List.take_succ_cons, List.sum_cons]
      have := locate_spec (ns := ns) (i := i - n) (by simp at h; lia)
      lia

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) :
    (concat as axis h).shape = concatShape (shapes as) axis := by rfl

@[simp] theorem getElem_concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis)
    (j : List Nat) (hj : InBounds j (concat as axis h).shape) :
    (concat as axis h)[j] =
      (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h (by simpa using hj)))[
        j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h (by simpa using hj)) := by
  simp [concat]

/-- `concat?` with an axis succeeds exactly when the axis is valid for the first array and the shapes
are compatible along it. -/
theorem concat?_some_eq {as : List (NDArray α)} {ax : Int} {k : Nat}
    (hk : normalizeAxis ((as.headD default).ndim) ax = some k) (h : ConcatCompat (shapes as) k) :
    concat? as (some ax) = some (concat as k h) := by
  cases as with
  | nil => exact h.elim
  | cons a rest =>
    simp only [List.headD_cons] at hk
    simp only [concat?, hk, h, ↓reduceDIte]

theorem concat?_none_eq {as : List (NDArray α)} (h : as ≠ []) :
    concat? as none = some (concatFlat as h) := by
  cases as with
  | nil => exact absurd rfl h
  | cons a rest => rfl

@[simp] theorem shape_stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) :
    (stack as s hs axis hax).shape = s.insertIdx axis as.length := by rfl

@[simp] theorem getElem_stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) (j : List Nat) (hj : InBounds j (stack as s hs axis hax).shape) :
    (stack as s hs axis hax)[j] =
      (as[j.getD axis 0]'(stack_getD_lt hax (show InBounds j (s.insertIdx axis as.length) by simpa using hj)))[j.eraseIdx axis]'(by
        rw [hs _ (List.getElem_mem _)]
        exact stack_inBounds (show InBounds j (s.insertIdx axis as.length) by simpa using hj)) := by
  simp [stack]

/-- `stack?` succeeds on arrays of the same shape with a valid axis. -/
theorem stack?_eq {a : NDArray α} {rest : List (NDArray α)} {axis : Int} {k : Nat}
    (hs : ∀ b ∈ a :: rest, b.shape = a.shape) (hk : normalizeAxis (a.ndim + 1) axis = some k) :
    stack? (a :: rest) axis = some (stack (a :: rest) a.shape hs k (stack_axis_le hk)) := by
  simp only [stack?]
  split
  · split
    · rename_i h; rw [hk] at h; cases h
    · rename_i k' h; rw [hk] at h; cases h; rfl
  · contradiction

@[simp] theorem shape_select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) :
    (a.select axis k hk).shape = a.shape.eraseIdx axis := by rfl

@[simp] theorem getElem_select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0)
    (j : List Nat) (hj : InBounds j (a.select axis k hk).shape) :
    (a.select axis k hk)[j] = a[j.insertIdx axis k]'(select_inBounds hk (by simpa using hj)) :=
  getElem_gather a _ _ _ j hj

@[simp] theorem length_unstack (a : NDArray α) (axis : Nat) :
    (a.unstack axis).length = a.shape.getD axis 0 := by
  simp [unstack]

@[simp] theorem getElem_unstack (a : NDArray α) (axis k : Nat) (hk : k < (a.unstack axis).length) :
    (a.unstack axis)[k] = a.select axis k (by simpa using hk) := by
  simp [unstack]

theorem unstack?_eq {a : NDArray α} {axis : Int} {k : Nat} (hk : normalizeAxis a.ndim axis = some k) :
    a.unstack? axis = some (a.unstack k) := by
  simp [unstack?, hk]

theorem shape_of_mem_unstack {a : NDArray α} {axis : Nat} :
    ∀ b ∈ a.unstack axis, b.shape = a.shape.eraseIdx axis := by
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
  simp

/-- Stacking the subarrays of `a` along `axis` gives `a` back. -/
theorem stack_unstack (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) :
    stack (a.unstack axis) (a.shape.eraseIdx axis) shape_of_mem_unstack axis
      (by have : axis < a.shape.length := hax; rw [List.length_eraseIdx_of_lt this]; lia) = a := by
  have hax' : axis < a.shape.length := hax
  have hs : (a.shape.eraseIdx axis).insertIdx axis (a.unstack axis).length = a.shape := by
    rw [length_unstack, eraseIdx_insertIdx_eq_set hax', List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hax', Option.getD_some, List.set_getElem_self]
  refine NDArray.ext hs fun j h1 h2 => ?_
  have hlen : axis < j.length := by rw [h2.length_eq]; exact hax'
  rw [getElem_stack]
  simp only [getElem_unstack, getElem_select]
  exact getElem_congr (by rw [eraseIdx_insertIdx_eq_set hlen, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some, List.set_getElem_self]) _

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_tile (a : NDArray α) (reps : List Nat) :
    (a.tile reps).shape = tileShape a.shape reps := by rfl

@[simp] theorem getElem_tile (a : NDArray α) (reps : List Nat) (j : List Nat)
    (hj : InBounds j (a.tile reps).shape) :
    (a.tile reps)[j] = a[tileSource a.shape reps j]'(inBounds_tileSource (by simpa using hj)) :=
  getElem_gather a _ _ _ j hj

/-- `tile?` succeeds on nonnegative repetitions. -/
theorem tile?_eq {a : NDArray α} {reps : List Int} (h : ∀ r ∈ reps, 0 ≤ r) :
    a.tile? reps = some (a.tile (reps.map Int.toNat)) := by
  have hany : ((List.zip (padLeft a.shape reps.length)
      (List.replicate (a.shape.length - reps.length) false ++ reps.map fun k => decide (k < 0))).any
        fun (n, neg) => neg && (n != 0 || a.shape.size != 0)) = false := by
    rw [List.any_eq_false]
    rintro ⟨n, neg⟩ hp
    have hneg := (List.of_mem_zip hp).2
    simp only [List.mem_append, List.mem_replicate, List.mem_map] at hneg
    rcases hneg with ⟨-, rfl⟩ | ⟨r, hr, rfl⟩
    · simp
    · have := h r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro; lia
  simp only [tile?, hany, Bool.false_eq_true, ↓reduceIte]

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_repeat (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) :
    (a.repeat axis repeats h).shape = a.shape.set axis repeats.sum := by rfl

@[simp] theorem getElem_repeat (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) (j : List Nat) (hj : InBounds j (a.repeat axis repeats h).shape) :
    (a.repeat axis repeats h)[j] = a[j.set axis (locate repeats (j.getD axis 0)).1]'(repeat_inBounds h (by simpa using hj)) :=
  getElem_gather a _ _ _ j hj

/-- `repeat?` succeeds along a valid axis of an array with axes, with one nonnegative repetition per
position along the axis. -/
theorem repeat?_eq {a : NDArray α} {repeats : List Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (hpos : ∀ r ∈ repeats, 0 ≤ r)
    (hlen : (repeats.map Int.toNat).length = a.shape.getD k 0) :
    a.repeat? repeats (some ax) = some (a.repeat k (repeats.map Int.toNat) hlen) := by
  have hreps : (if repeats.length = 1 then List.replicate (a.shape.getD k 0) (repeats.headD 0)
      else repeats) = repeats := by
    split
    · rename_i h1
      match repeats, h1 with
      | [r], _ =>
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hlen
        rw [← hlen]; rfl
    · rfl
  have hany : (repeats.any fun x => decide (x < 0)) = false := by
    rw [List.any_eq_false]
    intro x hx
    have := hpos x hx
    simp only [decide_eq_true_eq]
    lia
  simp only [repeat?, hnd, ↓reduceIte, hk, Option.map_some, hreps, hany, Bool.false_eq_true, hlen,
    ↓reduceDIte]

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) : (a.squeeze m hm h1).shape = keptShape m a.shape := by rfl

@[simp] theorem getElem_squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) (j : List Nat) (hj : InBounds j (a.squeeze m hm h1).shape) :
    (a.squeeze m hm h1)[j] =
      a[interleave m j (List.replicate (reducedShape m a.shape).length 0)]'(squeeze_inBounds hm h1 (by simpa using hj)) :=
  getElem_gather a _ _ _ j hj

/-- `squeeze?` succeeds on valid axes of length `1`. -/
theorem squeeze?_eq {a : NDArray α} {axes : List Int} {m : List Bool}
    (hm : axisMask a.ndim (some axes) = some m) (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) :
    a.squeeze? (some axes) = some (a.squeeze m (length_axisMask hm) h1) := by
  simp only [squeeze?]
  split
  · rename_i h; rw [hm] at h; cases h
  · rename_i m' h
    rw [hm] at h
    cases h
    split
    · rfl
    · contradiction

end NDArray

theorem flipIndex_flipIndex : {m : List Bool} → {s : Shape} → {i : List Nat} → InBounds i s →
    flipIndex m s (flipIndex m s i) = i
  | b :: m, n :: s, i :: is, h => by
    simp only [flipIndex, List.cons.injEq]
    refine ⟨?_, flipIndex_flipIndex h.2⟩
    have := h.1
    split <;> lia
  | [], _, _, _ => by simp [flipIndex]
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: _, [], _ :: _, h => h.elim

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_flip (a : NDArray α) (m : List Bool) : (a.flip m).shape = a.shape := by rfl

@[simp] theorem getElem_flip (a : NDArray α) (m : List Bool) (j : List Nat)
    (hj : InBounds j (a.flip m).shape) :
    (a.flip m)[j] = a[flipIndex m a.shape j]'(inBounds_flipIndex (m := m) (s := a.shape) (by simpa using hj)) :=
  getElem_gather a _ _ _ j hj

/-- Flipping twice along the same axes gives the array back. -/
@[simp] theorem flip_flip (a : NDArray α) (m : List Bool) : (a.flip m).flip m = a := by
  ext j hj
  · rfl
  · simp only [getElem_flip, shape_flip]
    exact getElem_congr (flipIndex_flipIndex hj) _

theorem flip?_eq {a : NDArray α} {axis : Option (List Int)} {m : List Bool}
    (hm : axisMask a.ndim axis = some m) : a.flip? axis = some (a.flip m) := by
  simp [flip?, hm]

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_roll (a : NDArray α) (shifts : List Int) : (a.roll shifts).shape = a.shape := by rfl

@[simp] theorem getElem_roll (a : NDArray α) (shifts : List Int) (j : List Nat)
    (hj : InBounds j (a.roll shifts).shape) :
    (a.roll shifts)[j] = a[rollIndex shifts a.shape j]'(inBounds_rollIndex (ts := shifts) (s := a.shape) (by simpa using hj)) :=
  getElem_gather a _ _ _ j hj

@[simp] theorem shape_rollFlat (a : NDArray α) (t : Int) : (a.rollFlat t).shape = a.shape := by rfl

@[simp] theorem getElem_rollFlat (a : NDArray α) (t : Int) (j : List Nat)
    (hj : InBounds j (a.rollFlat t).shape) :
    (a.rollFlat t)[j] = a[rollFlatIndex a.shape t j]'(inBounds_rollFlatIndex (s := a.shape) (t := t) (by simpa using hj)) :=
  getElem_gather a _ _ _ j hj

theorem roll?_none (a : NDArray α) (shift : List Int) : a.roll? shift none = some (a.rollFlat shift.sum) := by rfl

/-- `roll?` succeeds on valid axes with one shift each. -/
theorem roll?_eq {a : NDArray α} {shift axes : List Int} {ks : List Nat} (hnd : a.ndim ≠ 0)
    (hks : axes.mapM (normalizeAxis a.ndim) = some ks) (hlen : shift.length = ks.length) :
    a.roll? shift (some axes) = some (a.roll (rollShifts a.ndim (shift.zip ks))) := by
  simp only [roll?, hks, hlen, ↓reduceIte, hnd]

/-- On valid axes, `moveaxes?` is `permuteDims?` with the permutation of NumPy's `moveaxis`. -/
theorem moveaxes?_eq {a : NDArray α} {source destination : List Int} {src dst : List Nat}
    (hs : source.mapM (normalizeAxis a.ndim) = some src)
    (hd : destination.mapM (normalizeAxis a.ndim) = some dst)
    (h : src.Nodup ∧ dst.Nodup ∧ src.length = dst.length) :
    a.moveaxes? source destination = a.permuteDims? (moveaxesPerm a.ndim src dst) := by
  simp only [moveaxes?, hs, hd, h, and_self, ↓reduceIte]

end NDArray

end Numeric
