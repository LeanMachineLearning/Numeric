/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Dims
public import Numeric.NDArray.Split
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Join
import all Numeric.NDArray.Dims

/-!
# `append` and `delete`

* `append?` is NumPy's `append(a, values, axis)`: `concat?` of the two arrays along `axis`, or of
  the two flattened arrays if `axis` is `none`.
* `delete?` is NumPy's `delete(a, obj, axis)` for a list of integer positions (negative positions
  count from the end, repeated positions are deleted once): the `take` of the positions that remain
  (`deleteKeep`), in increasing order. `deleteMask?` deletes the positions where a Boolean mask is
  true. Without an axis, both work on the flattened array.
-/

public section

universe u

namespace Numeric

/-- The positions `p < n` that are not among the positions `obj` (negative positions count from
the end). -/
@[expose] def deleteKeep (n : Nat) (obj : List Int) : List Nat :=
  (List.range n).filter fun p => !obj.any fun i => wrapIndex n i == p

/-- The positions `p < n` where the mask is false. -/
@[expose] def maskKeep (mask : List Bool) : List Nat :=
  (List.range mask.length).filter fun p => !mask.getD p false

/-- The positions of `keep` as an index array. -/
@[expose] def keepIndices (keep : List Nat) : NDArray Int :=
  NDArray.ofArray [keep.length] (keep.map fun (p : Nat) => (p : Int)).toArray (by simp)

theorem keepIndices_valid {keep : List Nat} {n : Nat} (h : ∀ p ∈ keep, p < n) :
    IndicesIn (keepIndices keep) n := by
  intro x hx
  simp only [keepIndices, NDArray.toList, NDArray.toArray_ofArray, List.toList_toArray,
    List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have : p < n := h p hp
  constructor <;> lia

theorem lt_of_mem_deleteKeep {n : Nat} {obj : List Int} : ∀ p ∈ deleteKeep n obj, p < n := by
  intro p hp
  simp only [deleteKeep, List.mem_filter, List.mem_range] at hp
  exact hp.1

theorem lt_of_mem_maskKeep {mask : List Bool} : ∀ p ∈ maskKeep mask, p < mask.length := by
  intro p hp
  simp only [maskKeep, List.mem_filter, List.mem_range] at hp
  exact hp.1

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `append(a, values, axis)`. -/
def append? (a v : NDArray α) (axis : Option Int := none) : Option (NDArray α) :=
  match axis with
  | none => concat? [a.ravel, v.ravel] (some 0)
  | some ax => concat? [a, v] (some ax)

/-- The array and the axis on which `delete` works: `a` and the normalized `axis`, or the flattened
`a` and `0` if `axis` is `none`. -/
def deleteTarget (a : NDArray α) (axis : Option Int) : Option ((b : NDArray α) × {k : Nat // k < b.ndim}) :=
  match axis with
  | none => some ⟨a.ravel, 0, by simp [ravel, flatten, reshape, ndim]⟩
  | some ax =>
    match h : normalizeAxis a.ndim ax with
    | some k => some ⟨a, k, normalizeAxis_lt h⟩
    | none => none

/-- NumPy's `delete(a, obj, axis)` for a list of integer positions. `none` where NumPy raises: an
invalid axis, or a position out of range. -/
def delete? (a : NDArray α) (obj : List Int) (axis : Option Int := none) : Option (NDArray α) := do
  let ⟨b, k, hk⟩ ← a.deleteTarget axis
  let n := b.shape.getD k 0
  if obj.all fun i => -(n : Int) ≤ i && i < n then
    some (b.take (keepIndices (deleteKeep n obj)) k hk (keepIndices_valid lt_of_mem_deleteKeep))
  else none

/-- NumPy's `delete(a, mask, axis)` for a Boolean mask of the length of the axis. -/
def deleteMask? (a : NDArray α) (mask : List Bool) (axis : Option Int := none) :
    Option (NDArray α) := do
  let ⟨b, k, hk⟩ ← a.deleteTarget axis
  if h : mask.length = b.shape.getD k 0 then
    some (b.take (keepIndices (maskKeep mask)) k hk (keepIndices_valid (h ▸ lt_of_mem_maskKeep)))
  else none

end NDArray

end Numeric
