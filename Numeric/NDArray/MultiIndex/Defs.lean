/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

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
# Indices held by broadcast index arrays

The definitions that the specification `NDArray.takeAxes` (`Numeric.NDArray.MultiIndex`) and its
code (`Numeric.NDArray.MultiIndex.Impl`) share: the indices that index arrays, broadcast to a shape
`B`, hold at `b ∈ B`, counted from the end when negative (`bcastIndexAt`, `bcastIndices`), and the
bound of these indices (`inBounds_bcastIndices`).
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- The index along an axis of length `n` that an index array `x`, broadcast to `B`, holds at
`b ∈ B`, counted from the end when negative (`0` outside `x`). -/
@[expose] def bcastIndexAt (x : NDArray Int) (n : Nat) (b : List Nat) : Nat :=
  wrapIndex n (x.toArray.getD (flatIndex x.shape (broadcastIndex x.shape b)) 0)

theorem mem_toList_of_bcast {x : NDArray Int} {B : Shape} (h : BroadcastsTo x.shape B) {b : List Nat}
    (hb : InBounds b B) :
    x.toArray.getD (flatIndex x.shape (broadcastIndex x.shape b)) 0 ∈ x.toList := by
  have hx := inBounds_broadcastIndex h hb
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (flatIndex_lt_size_toArray hx),
    Option.getD_some, toList]
  exact Array.getElem_mem_toList _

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

end NDArray

end Numeric
