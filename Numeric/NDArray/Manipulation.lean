/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic

/-!
# Manipulation

Operations that move entries around without computing with them: `reshape`, `permuteDims`,
`matrixTranspose`, `expandDims`, `squeeze`, `flip`, `moveaxis`, `roll`.

Most of them are instances of `gather`: the entry of the result at `j` is the entry of the input at
`g j`, for an index map `g`. Their specifications are the corresponding `getElem_*` theorems.

Axis arguments are natural numbers here. The array API also accepts negative axes, counted from the
end: `normalizeAxis` converts them.
-/

@[expose] public section

universe u v

namespace Numeric

open Shape

/-- Converts an axis given as in the array API, possibly negative and then counted from the end, to
an axis in `0, …, ndim - 1`. -/
def normalizeAxis (ndim : Nat) (axis : Int) : Option Nat :=
  if 0 ≤ axis ∧ axis < ndim then some axis.toNat
  else if axis < 0 ∧ -axis ≤ ndim then some (ndim - (-axis).toNat)
  else none

theorem normalizeAxis_lt {ndim : Nat} {axis : Int} {k : Nat} (h : normalizeAxis ndim axis = some k) :
    k < ndim := by
  unfold normalizeAxis at h
  split at h
  · cases h; lia
  · split at h
    · cases h; lia
    · cases h

/-- `IsPermutation p n`: the list `p` has length `n` and contains each of `0, …, n - 1`. -/
def IsPermutation (p : List Nat) (n : Nat) : Prop := p.length = n ∧ ∀ m < n, m ∈ p

instance (p : List Nat) (n : Nat) : Decidable (IsPermutation p n) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### Gather -/

/-- The array of shape `t` whose entry at `j` is the entry of `a` at `g j`. -/
@[inline] def gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) : NDArray α :=
  ofFn t fun j hj => a[g j]'(hg j hj)

@[simp] theorem shape_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) : (a.gather t g hg).shape = t := rfl

@[simp] theorem getElem_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (j : List Nat)
    (hj : InBounds j (a.gather t g hg).shape) : (a.gather t g hg)[j] = a[g j]'(hg j hj) := by
  simp [gather]

/-! ### Reshape -/

/-- Gives `a` the shape `s`, which must have as many entries. The entries keep their row-major
order. This copies nothing. -/
def reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) : NDArray α where
  shape := s
  buf := a.buf
  size_buf := by rw [a.size_buf, h]

@[simp] theorem shape_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    (a.reshape s h).shape = s := rfl

@[simp] theorem toArray_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    (a.reshape s h).toArray = a.toArray := rfl

theorem getElem_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) (j : List Nat)
    (hj : InBounds j (a.reshape s h).shape) :
    (a.reshape s h)[j] =
      a[unflattenIndex a.shape (flatIndex s j)]'(inBounds_unflattenIndex (h ▸ flatIndex_lt hj)) := by
  have hj' : InBounds j s := hj
  have hk : flatIndex s j < a.shape.size := h ▸ flatIndex_lt hj'
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [toArray_reshape, shape_reshape, flatIndex_unflattenIndex hk]

/-- Fills in the unknown axis, if any, of a shape given as in the array API: the axis given as `-1`.
As NumPy does, any negative length marks the unknown axis. -/
def inferShape (size : Nat) (s : List Int) : Option Shape :=
  let knownSize := ((s.filter (0 ≤ ·)).map Int.toNat).prod
  match s.countP (· < 0) with
  | 0 => some (s.map Int.toNat)
  | 1 =>
    if knownSize ≠ 0 ∧ size % knownSize = 0 then
      some (s.map fun d => if d < 0 then size / knownSize else d.toNat)
    else none
  | _ => none

/-- Gives `a` the shape `s`, in which one axis may be `-1`, to be inferred from the number of entries.
Returns `none` if the number of entries does not match. -/
def reshape? (a : NDArray α) (s : List Int) : Option (NDArray α) :=
  match inferShape a.shape.size s with
  | none => none
  | some s' => if h : s'.size = a.shape.size then some (a.reshape s' h) else none

/-- The 1-dimensional array of the entries of `a`, in row-major order. -/
def flatten (a : NDArray α) : NDArray α := a.reshape [a.shape.size] (by simp)

@[simp] theorem toArray_flatten (a : NDArray α) : a.flatten.toArray = a.toArray := rfl

/-! ### Permuting axes -/

/-- The multi-index of the input of `permuteDims` that lands at the multi-index `j` of the result. -/
def permuteSource (p : List Nat) (n : Nat) (j : List Nat) : List Nat :=
  (List.range n).map fun m => j.getD (p.idxOf m) 0

/-- The shape of `permuteDims`: axis `k` of the result is axis `p[k]` of the input. -/
def permuteShape (s : Shape) (p : List Nat) : Shape := p.map fun k => s.getD k 0

theorem inBounds_permuteSource {s : Shape} {p : List Nat} (hp : IsPermutation p s.length)
    {j : List Nat} (hj : InBounds j (permuteShape s p)) : InBounds (permuteSource p s.length j) s := by
  rw [inBounds_iff] at hj ⊢
  obtain ⟨hjl, hjk⟩ := hj
  refine ⟨by simp [permuteSource], fun m hm => ?_⟩
  simp only [permuteSource, List.length_map, List.length_range] at hm
  have hmem : m ∈ p := hp.2 m hm
  have hidx : p.idxOf m < p.length := List.idxOf_lt_length_of_mem hmem
  have hjlen : p.idxOf m < j.length := by simpa [hjl, permuteShape] using hidx
  have := hjk (p.idxOf m) hjlen
  simp only [permuteShape, List.getElem_map, List.getElem_idxOf hidx] at this
  simp only [permuteSource, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjlen, Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] using this

/-- Permutes the axes of `a`: axis `k` of the result is axis `p[k]` of `a`. -/
def permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) : NDArray α :=
  a.gather (permuteShape a.shape p) (permuteSource p a.ndim) fun _ hj => inBounds_permuteSource hp hj

@[simp] theorem shape_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) :
    (a.permuteDims p hp).shape = permuteShape a.shape p := rfl

@[simp] theorem getElem_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim)
    (j : List Nat) (hj : InBounds j (a.permuteDims p hp).shape) :
    (a.permuteDims p hp)[j] = a[permuteSource p a.ndim j]'(inBounds_permuteSource hp hj) :=
  getElem_gather a _ _ _ j hj

/-- Permutes the axes of `a`, if `p` is a permutation of its axes. -/
def permuteDims? (a : NDArray α) (p : List Nat) : Option (NDArray α) :=
  if hp : IsPermutation p a.ndim then some (a.permuteDims p hp) else none

theorem isPermutation_reverse_range (n : Nat) : IsPermutation (List.range n).reverse n := by
  simp [IsPermutation]

/-- Reverses the order of the axes, as NumPy's `a.T`. -/
def transpose (a : NDArray α) : NDArray α :=
  a.permuteDims (List.range a.ndim).reverse (isPermutation_reverse_range _)

/-- The permutation that swaps the last two of `n` axes. -/
def swapLastTwo (n : Nat) : List Nat := List.range (n - 2) ++ [n - 1, n - 2]

theorem isPermutation_swapLastTwo {n : Nat} (hn : 2 ≤ n) : IsPermutation (swapLastTwo n) n := by
  refine ⟨by simp [swapLastTwo]; lia, fun m hm => ?_⟩
  simp only [swapLastTwo, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  lia

/-- Transposes the last two axes, as the array API's `matrix_transpose`. -/
def matrixTranspose (a : NDArray α) (h : 2 ≤ a.ndim) : NDArray α :=
  a.permuteDims (swapLastTwo a.ndim) (isPermutation_swapLastTwo h)

/-- The permutation of `n` axes that moves axis `src` to position `dst`. -/
def moveaxisPerm (n src dst : Nat) : List Nat :=
  ((List.range n).erase src).insertIdx dst src

/-- Moves axis `src` of `a` to position `dst`, keeping the other axes in order. -/
def moveaxis? (a : NDArray α) (src dst : Nat) : Option (NDArray α) :=
  a.permuteDims? (moveaxisPerm a.ndim src dst)

/-! ### Adding and removing axes of length one -/

theorem inBounds_eraseIdx {s : Shape} {k : Nat} (hk : k ≤ s.length) {j : List Nat}
    (hj : InBounds j (s.insertIdx k 1)) : InBounds (j.eraseIdx k) s := by
  rw [inBounds_iff] at hj ⊢
  obtain ⟨hl, hlt⟩ := hj
  have hlen : (s.insertIdx k 1).length = s.length + 1 := List.length_insertIdx_of_le_length hk 1
  have hk' : k < j.length := by lia
  refine ⟨by rw [List.length_eraseIdx_of_lt hk']; lia, ?_⟩
  intro m hm
  rw [List.length_eraseIdx_of_lt hk'] at hm
  rw [List.getElem_eraseIdx]
  split
  · have := hlt m (by lia)
    rwa [List.getElem_insertIdx_of_lt (by lia)] at this
  · have := hlt (m + 1) (by lia)
    rwa [List.getElem_insertIdx_of_gt (by lia)] at this

/-- Inserts an axis of length `1` at position `k`. -/
def expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) : NDArray α :=
  a.gather (a.shape.insertIdx k 1) (fun j => j.eraseIdx k) fun _ hj => inBounds_eraseIdx hk hj

@[simp] theorem shape_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) :
    (a.expandDims k hk).shape = a.shape.insertIdx k 1 := rfl

@[simp] theorem getElem_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.expandDims k hk).shape) :
    (a.expandDims k hk)[j] = a[j.eraseIdx k]'(inBounds_eraseIdx hk hj) :=
  getElem_gather a _ _ _ j hj

end NDArray

end Numeric
