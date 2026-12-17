/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.MultiIndex
import all Numeric.NDArray.MultiIndex
public import Numeric.Spec.NDArray.AdvancedIndex
public import Numeric.Spec.NDArray.Manipulation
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
# Properties of `Numeric.NDArray.MultiIndex`

The theorems about the definitions of `Numeric.NDArray.MultiIndex`: the shape and the entries of
`takeAxes`, the core of indexing with several arrays. The definitions, and the lemmas their code
needs, are in `Numeric.NDArray.MultiIndex`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_takeAxes (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))) :
    (c.takeAxes p xs B hp hB hin).shape = c.shape.take p ++ B ++ c.shape.drop (p + xs.length) := by
  rfl

/-- The indices that the arrays `xs`, broadcast to `B`, hold at `b ∈ B`, along the axes of lengths
`ns`, counted from the end when negative. -/
@[expose] def bcastIndices (xs : List (NDArray Int)) (ns : List Nat) (b : List Nat) : List Nat :=
  (xs.zip ns).map fun xn => bcastIndexAt xn.1 xn.2 b

theorem inBounds_bcastIndices {xs : List (NDArray Int)} {ns : List Nat} {B : Shape}
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) (hlen : xs.length = ns.length)
    (hin : ∀ (t : Nat) (ht : t < xs.length), IndicesIn xs[t] (ns[t]'(hlen ▸ ht))) {b : List Nat}
    (hb : InBounds b B) : InBounds (bcastIndices xs ns b) ns := by
  refine inBounds_iff.2 ⟨by simp [bcastIndices, hlen], fun t ht => ?_⟩
  simp only [bcastIndices, List.length_map, List.length_zip] at ht
  have ht1 : t < xs.length := by lia
  simp only [bcastIndices, List.getElem_map, List.getElem_zip, bcastIndexAt]
  have hmem := mem_toList_of_bcast (hB _ (List.getElem_mem ht1)) hb
  have := hin t ht1 _ hmem
  exact wrapIndex_lt this.1 this.2

theorem shape_split (s : Shape) (p m : Nat) : s.take p ++ (s.drop p).take m ++ s.drop (p + m) = s := by
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem toArray_getElem_eq (a : NDArray α) {k : Nat} (hk : k < a.shape.size) :
    a.toArray[k]'(by rw [size_toArray]; exact hk) =
      a[unflattenIndex a.shape k]'(inBounds_unflattenIndex hk) := by
  rw [getElem_eq_toArray]
  exact getElem_congr_idx (flatIndex_unflattenIndex hk).symm

/-- `take` along the middle axis of an array of shape `[n₀, n₁, n₂]`, as a position in its buffer. -/
theorem getElem_take_mid (y : NDArray α) (pos : NDArray Int) (h1 : 1 < y.ndim)
    (h2 : IndicesIn pos (y.shape.getD 1 0)) {n₀ n₁ n₂ : Nat} (hy : y.shape = [n₀, n₁, n₂])
    {i₀ i₂ : Nat} {bb : List Nat} (hi₀ : i₀ < n₀) (hbb : InBounds bb pos.shape) (hi₂ : i₂ < n₂)
    (hj : InBounds ([i₀] ++ (bb ++ [i₂])) (y.take pos 1 h1 h2).shape) :
    (y.take pos 1 h1 h2)[[i₀] ++ (bb ++ [i₂])] =
      y.toArray[(i₀ * n₁ + wrapIndex n₁ pos[bb]) * n₂ + i₂]'(by
        have hw : wrapIndex n₁ pos[bb] < n₁ := by
          have hm : pos[bb] ∈ pos.toList := by
            rw [getElem_eq_toArray, toList]; exact Array.getElem_mem_toList _
          have := h2 _ hm
          rw [hy] at this
          exact wrapIndex_lt this.1 this.2
        rw [size_toArray, hy]
        simp only [size_cons, size_nil, Nat.mul_one]
        have := Storage.lt_mul_of_row (Storage.lt_mul_of_row hi₀ hw) hi₂
        rwa [Nat.mul_assoc] at this) := by
  rw [getElem_take]
  have hl : bb.length = pos.ndim := hbb.length_eq
  rw [getElem_eq_toArray]
  have hd : ([i₀] ++ (bb ++ [i₂])).drop 1 = bb ++ [i₂] := rfl
  have ht : (bb ++ [i₂]).take pos.ndim = bb := by rw [← hl]; simp
  have hdd : ([i₀] ++ (bb ++ [i₂])).drop (1 + pos.ndim) = [i₂] := by
    rw [← hl, Nat.add_comm, ← List.drop_drop]; simp
  have htk : ([i₀] ++ (bb ++ [i₂])).take 1 = [i₀] := rfl
  apply _root_.getElem_congr_idx
  simp only [hd, ht, hdd, htk, hy]
  simp only [List.singleton_append, List.getD_cons_succ, List.getD_cons_zero, flatIndex_cons_cons,
    size_cons, size_nil, Nat.mul_one]
  generalize wrapIndex n₁ pos[bb] = w
  simp only [flatIndex, Nat.add_zero]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The entries of `takeAxes`: the entry at `jp ++ b ++ jq` is the entry of `c` at
`jp ++ w ++ jq`, where `w` holds the indices of the arrays `xs` at `b`, counted from the end when
negative. -/
theorem getElem_takeAxes (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia)))
    {jp b jq : List Nat} (hjp : InBounds jp (c.shape.take p)) (hb : InBounds b B)
    (hjq : InBounds jq (c.shape.drop (p + xs.length))) :
    (c.takeAxes p xs B hp hB hin)[jp ++ b ++ jq]'(by
        rw [shape_takeAxes]; exact inBounds_append (inBounds_append hjp hb) hjq) =
      c[jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq]'(by
        have hK : xs.length = ((c.shape.drop p).take xs.length).length := by
          simp [ndim] at hp ⊢; lia
        have := inBounds_append (inBounds_append hjp (inBounds_bcastIndices hB hK hin hb)) hjq
        rwa [shape_split] at this) := by
  have hK : xs.length = ((c.shape.drop p).take xs.length).length := by
    simp [ndim] at hp ⊢; lia
  have hw := inBounds_bcastIndices hB hK hin hb
  -- The positions in the buffer of `c`.
  have hfP := flatIndex_lt hjp
  have hfQ := flatIndex_lt hjq
  have hfK := flatIndex_lt hw
  have hfB := flatIndex_lt hb
  have hjpl := hjp.length_eq
  have hbl := hb.length_eq
  have hwl := hw.length_eq
  -- The entry of the flat positions at `b`.
  have hpos : (flatPositions xs ((c.shape.drop p).take xs.length) B)[b]'(by
      rw [shape_flatPositions _ _ B hB]; exact hb) =
      (flatIndex ((c.shape.drop p).take xs.length)
        (bcastIndices xs ((c.shape.drop p).take xs.length) b) : Int) := by
    have hm : (xs.zip ((c.shape.drop p).take xs.length)).map (·.2) =
        (c.shape.drop p).take xs.length := List.map_snd_zip (by lia)
    rw [getElem_flatPositions _ _ B hB, hm]
    rfl
  -- The right-hand side as a position in the buffer of `c`.
  rw [getElem_eq_toArray (a := c)]
  have hc : flatIndex c.shape (jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq) =
      (flatIndex (c.shape.take p) jp * Shape.size ((c.shape.drop p).take xs.length) +
        flatIndex ((c.shape.drop p).take xs.length)
          (bcastIndices xs ((c.shape.drop p).take xs.length) b)) *
        Shape.size (c.shape.drop (p + xs.length)) + flatIndex (c.shape.drop (p + xs.length)) jq := by
    calc flatIndex c.shape (jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq)
        = flatIndex (c.shape.take p ++ (c.shape.drop p).take xs.length ++ c.shape.drop (p + xs.length))
            (jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq) := by
          rw [shape_split]
      _ = _ := by
          rw [flatIndex_append (by simp only [List.length_append, hjpl, hwl]),
            flatIndex_append hjpl]
  rw [_root_.getElem_congr_idx hc]
  -- The left-hand side: the final reshape keeps the buffer of the `take`.
  rw [getElem_eq_toArray]
  simp only [takeAxes, toArray_reshape, shape_reshape]
  -- The position in the buffer of the `take`, as an entry of it.
  have hflat : flatIndex (c.shape.take p ++ B ++ c.shape.drop (p + xs.length)) (jp ++ b ++ jq) =
      flatIndex ([Shape.size (c.shape.take p)] ++ (B ++ [Shape.size (c.shape.drop (p + xs.length))]))
        ([flatIndex (c.shape.take p) jp] ++ (b ++ [flatIndex (c.shape.drop (p + xs.length)) jq])) := by
    rw [flatIndex_append (by simp [hjpl, hbl]), flatIndex_append hjpl]
    simp only [List.singleton_append, flatIndex_cons_cons, size_append, size_cons, size_nil,
      Nat.mul_one, flatIndex_append hbl]
    simp only [flatIndex, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [_root_.getElem_congr_idx hflat, toArray_getElem_eq]
  rotate_left
  · simp only [shape_take, shape_reshape, shape_flatPositions _ _ B hB, takeShape]
    exact flatIndex_lt (inBounds_append ⟨hfP, trivial⟩ (inBounds_append hb ⟨hfQ, trivial⟩))
  have hin3 : InBounds ([flatIndex (c.shape.take p) jp] ++
      (b ++ [flatIndex (c.shape.drop (p + xs.length)) jq])) ([Shape.size (c.shape.take p)] ++
        (B ++ [Shape.size (c.shape.drop (p + xs.length))])) :=
    inBounds_append ⟨hfP, trivial⟩ (inBounds_append hb ⟨hfQ, trivial⟩)
  simp only [shape_take, shape_reshape, shape_flatPositions _ _ B hB, takeShape,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    unflattenIndex_flatIndex hin3]
  rw [getElem_take_mid _ _ _ _ (shape_reshape _ _ _) hfP
    (by rw [shape_flatPositions _ _ B hB]; exact hb) hfQ]
  simp only [toArray_reshape]
  apply _root_.getElem_congr_idx
  rw [hpos]
  generalize flatIndex ((c.shape.drop p).take xs.length)
    (bcastIndices xs ((c.shape.drop p).take xs.length) b) = k
  have hk : ¬ ((k : Int) < 0) := by lia
  simp [wrapIndex, hk]

end NDArray

end Numeric
