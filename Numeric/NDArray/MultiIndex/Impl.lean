/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.MultiIndex.Defs
public import Numeric.NDArray.AdvancedIndex
public import Numeric.Properties.NDArray.AdvancedIndex
public import Numeric.Properties.NDArray.Manipulation
public import Numeric.Properties.NDArray.Broadcast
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
# The code of indexing with several arrays

`takeAxesImpl` computes `NDArray.takeAxes` (`Numeric.NDArray.MultiIndex`, where the `@[csimp]`
theorem `takeAxes_eq_takeAxesImpl` substitutes it) as one `take` along a merged axis, of the flat
positions `flatPositions`, which Horner's scheme computes once per entry of the broadcast shape
(`hornerLoop`).
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem broadcastCombine_of_compat : {t r : Shape} → BroadcastCompat t r →
    broadcastCombine r t = some r
  | [], [], _ => rfl
  | b :: t, a :: r, h => by
    have h1 : a = b ∨ b = 1 := by
      rcases h.1 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'
    simp only [broadcastCombine, h1, ↓reduceIte, broadcastCombine_of_compat h.2]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Broadcasting a shape `t` that broadcasts to `r` with `r` gives `r`. -/
theorem broadcastShapes_of_broadcastsTo {t r : Shape} (h : BroadcastsTo t r) :
    broadcastShapes r t = some r := by
  have hl : max r.length t.length = r.length := by have := h.1; lia
  have hr : padLeft r r.length = r := by simp [padLeft]
  rw [broadcastShapes, hl, hr]
  exact broadcastCombine_of_compat (broadcastsTo_iff_padLeft.1 h).2

/-- The steps of Horner's scheme of `flatPositions`, one broadcasting step per array, in place. -/
def hornerLoop : List (NDArray Int × Nat) → NDArray Int → NDArray Int
  | [], acc => acc
  | (x, n) :: L, acc =>
    if h : acc.shape = x.shape then
      -- `x` has the shape of the result: one pass, in place in `acc`.
      hornerLoop L (zipWithSameShapeSame (fun p v => p * (n : Int) + (wrapIndex n v : Int)) acc x h)
    else
      -- Wrap the indices of `x` once (`x` is then usually much smaller than the result), then add.
      hornerLoop L (zipWithSame! (fun p w => p * (n : Int) + w) acc
        (x.mapSame fun v => (wrapIndex n v : Int)))

/-- The flat positions in the shape `ns` selected by the index arrays `xs`, broadcast to `B`: the
entry at `b` is the row-major position in `ns` of the multi-index whose entry along axis `t` is the
entry of `xs[t]` at `b`, counted from the end when negative (`getElem_flatPositions`). Computed by
Horner's scheme, one broadcasting step per array, in place. -/
def flatPositions (xs : List (NDArray Int)) (ns : List Nat) (B : Shape) : NDArray Int :=
  hornerLoop (xs.zip ns) (NDArray.full B 0)

theorem shape_hornerLoop (B : Shape) : ∀ (L : List (NDArray Int × Nat)) (acc : NDArray Int),
    (∀ xn ∈ L, BroadcastsTo xn.1.shape B) → acc.shape = B → (hornerLoop L acc).shape = B
  | [], _, _, h => h
  | (x, n) :: L, acc, hL, hacc => by
    rw [hornerLoop]
    split
    · rename_i h
      apply shape_hornerLoop B L _ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      rw [shape_zipWithSameShapeSame, hacc]
    · apply shape_hornerLoop B L _ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      have hb : broadcastShapes acc.shape (x.mapSame fun v => (wrapIndex n v : Int)).shape =
          some B := by
        rw [hacc, shape_mapSame]
        exact broadcastShapes_of_broadcastsTo (hL (x, n) List.mem_cons_self)
      exact shape_zipWithSame! _ _ _ hb

theorem getElem_hornerLoop (B : Shape) : ∀ (L : List (NDArray Int × Nat)) (acc : NDArray Int)
    (hL : ∀ xn ∈ L, BroadcastsTo xn.1.shape B) (hacc : acc.shape = B) (b : List Nat)
    (hb : InBounds b B),
    (hornerLoop L acc)[b]'(by rw [shape_hornerLoop B L acc hL hacc]; exact hb) =
      acc[b]'(by rw [hacc]; exact hb) * Shape.size (L.map (·.2)) +
        flatIndex (L.map (·.2)) (L.map fun xn => bcastIndexAt xn.1 xn.2 b)
  | [], acc, _, hacc, b, hb => by simp [hornerLoop]
  | (x, n) :: L, acc, hL, hacc, b, hb => by
    have hxB := hL (x, n) List.mem_cons_self
    have hbi : InBounds b acc.shape := by rw [hacc]; exact hb
    have hx := inBounds_broadcastIndex hxB hb
    have hentry : x[broadcastIndex x.shape b]'hx =
        x.toArray.getD (flatIndex x.shape (broadcastIndex x.shape b)) 0 := by
      rw [getElem_eq_toArray, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (flatIndex_lt_size_toArray hx), Option.getD_some]
    by_cases h : acc.shape = x.shape
    · have hacc' : (zipWithSameShapeSame (fun p v => p * (n : Int) + (wrapIndex n v : Int))
          acc x h).shape = B := by
        rw [shape_zipWithSameShapeSame, hacc]
      have ih := getElem_hornerLoop B L _ (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hacc' b hb
      simp only [hornerLoop, h, ↓reduceDIte]
      rw [ih, getElem_zipWithSameShapeSame]
      have hxb : InBounds b x.shape := h ▸ hbi
      rw [_root_.getElem_congr_idx (c := x) (broadcastIndex_self hxb).symm]
      simp only [hentry, List.map_cons, size_cons, flatIndex_cons_cons, bcastIndexAt]
      push_cast
      rw [Int.add_mul, Int.mul_assoc, Int.add_assoc]
      rfl
    · have hbr : broadcastShapes acc.shape (x.mapSame fun v => (wrapIndex n v : Int)).shape =
          some B := by
        rw [hacc, shape_mapSame]; exact broadcastShapes_of_broadcastsTo hxB
      have hacc' : (zipWithSame! (fun p w => p * (n : Int) + w) acc
          (x.mapSame fun v => (wrapIndex n v : Int))).shape = B := by
        rw [shape_zipWithSame! _ _ _ hbr]
      have ih := getElem_hornerLoop B L _ (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hacc' b hb
      simp only [hornerLoop, h, ↓reduceDIte]
      rw [ih, getElem_zipWithSame! _ _ _ hbr, getElem_mapSame]
      rw [_root_.getElem_congr_idx (c := acc) (broadcastIndex_self hbi)]
      simp only [shape_mapSame, hentry, List.map_cons, size_cons, flatIndex_cons_cons,
        bcastIndexAt]
      push_cast
      rw [Int.add_mul, Int.mul_assoc, Int.add_assoc]

theorem shape_flatPositions (xs : List (NDArray Int)) (ns : List Nat) (B : Shape)
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) : (flatPositions xs ns B).shape = B := by
  rw [flatPositions]
  exact shape_hornerLoop B _ _ (fun xn hxn => hB _ (List.of_mem_zip hxn).1) (shape_full B 0)

/-- The entries of `flatPositions`: row-major positions in `ns`. -/
theorem getElem_flatPositions (xs : List (NDArray Int)) (ns : List Nat) (B : Shape)
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) (b : List Nat)
    (hb : InBounds b (flatPositions xs ns B).shape) :
    (flatPositions xs ns B)[b] = (flatIndex ((xs.zip ns).map (·.2))
      ((xs.zip ns).map fun xn => bcastIndexAt xn.1 xn.2 b) : Int) := by
  have hb' : InBounds b B := by rwa [shape_flatPositions xs ns B hB] at hb
  have := getElem_hornerLoop B (xs.zip ns) (NDArray.full B 0)
    (fun xn hxn => hB _ (List.of_mem_zip hxn).1) (shape_full B 0) b hb'
  refine this.trans ?_
  rw [getElem_full]
  simp

/-- Every flat position lies in `[0, size ns)` when the index arrays hold valid indices. -/
theorem flatPositions_valid (xs : List (NDArray Int)) (ns : List Nat) (B : Shape)
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) (hlen : xs.length = ns.length)
    (hin : ∀ (t : Nat) (ht : t < xs.length), IndicesIn xs[t] (ns[t]'(hlen ▸ ht))) :
    IndicesIn (flatPositions xs ns B) (Shape.size ns) := by
  intro v hv
  rw [toList, Array.mem_toList_iff, Array.mem_iff_getElem] at hv
  obtain ⟨k, hk, rfl⟩ := hv
  have hs := shape_flatPositions xs ns B hB
  have hkB : k < Shape.size B := by rw [size_toArray, hs] at hk; exact hk
  have hu' : InBounds (unflattenIndex B k) B := inBounds_unflattenIndex hkB
  have hu : InBounds (unflattenIndex B k) (flatPositions xs ns B).shape := by rw [hs]; exact hu'
  have e := getElem_flatPositions xs ns B hB _ hu
  have hf : flatIndex (flatPositions xs ns B).shape (unflattenIndex B k) = k := by
    rw [hs, flatIndex_unflattenIndex hkB]
  rw [getElem_eq_toArray, _root_.getElem_congr_idx hf] at e
  rw [e]
  have hm : (xs.zip ns).map (·.2) = ns := by simp [List.map_snd_zip, hlen]
  have hin' : InBounds ((xs.zip ns).map fun xn => bcastIndexAt xn.1 xn.2
      (unflattenIndex B k)) ((xs.zip ns).map (·.2)) := by
    refine inBounds_iff.2 ⟨by simp, fun t ht => ?_⟩
    simp only [List.length_map, List.length_zip] at ht
    have ht1 : t < xs.length := by lia
    simp only [List.getElem_map, List.getElem_zip, bcastIndexAt]
    have hmem := mem_toList_of_bcast (hB _ (List.getElem_mem ht1)) hu'
    have := hin t ht1 _ hmem
    exact wrapIndex_lt this.1 this.2
  have hlt := flatIndex_lt hin'
  rw [hm] at hlt
  constructor <;> lia

theorem size_three (c : NDArray α) (p m : Nat) :
    Shape.size [Shape.size (c.shape.take p), Shape.size ((c.shape.drop p).take m),
      Shape.size (c.shape.drop (p + m))] = c.shape.size := by
  conv => rhs; rw [← List.take_append_drop p c.shape, ← List.take_append_drop m (c.shape.drop p)]
  simp only [size_cons, size_nil, Nat.mul_one, size_append, List.drop_drop]

/-- `takeAxes`, as one gather along a merged axis: the take of the flat positions `flatPositions`
along the middle axis of `c` reshaped to three axes. -/
@[specialize] def takeAxesImpl (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))) :
    NDArray α :=
  let K := (c.shape.drop p).take xs.length
  let pos := flatPositions xs K B
  let y := c.reshape [Shape.size (c.shape.take p), Shape.size K,
    Shape.size (c.shape.drop (p + xs.length))] (size_three c p xs.length)
  let z := y.take pos 1 (by simp [y, ndim]) (by
    have := flatPositions_valid xs K B hB (by simp [K, ndim] at hp ⊢; lia) hin
    simpa [y] using this)
  z.reshape (c.shape.take p ++ B ++ c.shape.drop (p + xs.length)) (by
    simp only [shape_take, z, y, shape_reshape, takeShape, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, size_append, size_cons, size_nil, Nat.mul_one, pos,
      shape_flatPositions xs K B hB]
    rw [Nat.mul_assoc])

end NDArray

end Numeric
