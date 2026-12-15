/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine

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

/-- `IsPermutation p n`: the list `p` is a permutation of `0, …, n - 1`. -/
def IsPermutation (p : List Nat) (n : Nat) : Prop := p.Perm (List.range n)

instance (p : List Nat) (n : Nat) : Decidable (IsPermutation p n) :=
  List.decidablePerm _ _

theorem IsPermutation.length_eq {p : List Nat} {n : Nat} (h : IsPermutation p n) : p.length = n := by
  simpa using List.Perm.length_eq h

theorem IsPermutation.mem {p : List Nat} {n : Nat} (h : IsPermutation p n) {m : Nat} (hm : m < n) :
    m ∈ p :=
  (List.Perm.mem_iff h).2 (List.mem_range.2 hm)

theorem IsPermutation.lt_of_mem {p : List Nat} {n : Nat} (h : IsPermutation p n) {m : Nat}
    (hm : m ∈ p) : m < n :=
  List.mem_range.1 ((List.Perm.mem_iff h).1 hm)

theorem IsPermutation.nodup {p : List Nat} {n : Nat} (h : IsPermutation p n) : p.Nodup :=
  List.nodup_range.perm h.symm

theorem _root_.List.Perm.sum_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; lia
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- `dot` as a sum over positions. -/
theorem dot_eq_sum : ∀ (j : List Nat) (cs : List Int), j.length = cs.length →
    dot j cs = ((List.range j.length).map fun m => (j.getD m 0 : Int) * cs.getD m 0).sum
  | [], [], _ => by simp
  | x :: j, c :: cs, h => by
    rw [dot_cons_cons, dot_eq_sum j cs (by simpa using h), List.length_cons, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_getD_range (p : List Nat) : (List.range p.length).map (fun k => p.getD k 0) = p := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### Gather -/

/-- The array of shape `t` whose entry at `j` is the entry of `a` at `g j`. -/
@[specialize] def gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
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
  have hmem : m ∈ p := hp.mem hm
  have hidx : p.idxOf m < p.length := List.idxOf_lt_length_of_mem hmem
  have hjlen : p.idxOf m < j.length := by simpa [hjl, permuteShape] using hidx
  have := hjk (p.idxOf m) hjlen
  simp only [permuteShape, List.getElem_map, List.getElem_idxOf hidx] at this
  simp only [permuteSource, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjlen, Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] using this

/-- The affine certificate of `permuteDims`: the source of `j` has the position `dot j st`, where
`st` lists the row-major strides of the input in the order of `p`. -/
theorem dot_permuteSource {p : List Nat} {n : Nat} (hp : IsPermutation p n) {j : List Nat}
    (hj : j.length = n) (cs : List Int) (hcs : cs.length = n) :
    dot (permuteSource p n j) cs = dot j (p.map fun k => cs.getD k 0) := by
  have hpl := hp.length_eq
  rw [dot_eq_sum _ _ (by simp [permuteSource, hcs]), dot_eq_sum _ _ (by simp [hj, hpl])]
  simp only [permuteSource, List.length_map, List.length_range, hj]
  -- Reindex the left-hand side by the permutation.
  have hF : (List.range n).map (fun m => (((List.range n).map fun m => j.getD (p.idxOf m) 0).getD m 0 : Int) *
      cs.getD m 0) = (List.range n).map (fun m => (j.getD (p.idxOf m) 0 : Int) * cs.getD m 0) := by
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    simp [List.getD_eq_getElem?_getD, hm]
  have hmap : ∀ F : Nat → Int, p.map F = (List.range n).map (fun k => F (p.getD k 0)) := by
    intro F
    apply List.ext_getElem (by simp [hpl])
    intro i h₁ h₂
    have hi : i < p.length := by simpa using h₁
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hF, ← List.Perm.sum_int (List.Perm.map _ hp), hmap]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hkp : k < p.length := by lia
  have hidx : p.idxOf (p.getD k 0) = k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp, Option.getD_some]
    exact hp.nodup.idxOf_getElem k hkp
  rw [hidx]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp]

theorem length_permStrides {s : Shape} {p : List Nat} :
    (p.map fun k => (cstrides s).getD k 0).length = (permuteShape s p).length := by
  simp [permuteShape]

/-- Permutes the axes of `a`: axis `k` of the result is axis `p[k]` of `a`. This is an affine gather,
computed row by row. -/
@[specialize] def permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) :
    NDArray α :=
  a.gatherCert (permuteShape a.shape p) (permuteSource p a.ndim)
    (fun _ hj => inBounds_permuteSource hp hj) 0 (p.map fun k => (cstrides a.shape).getD k 0)
    length_permStrides fun j hj => by
      have hjl : j.length = a.ndim := by
        rw [hj.length_eq]; simp [permuteShape, hp.length_eq]
      rw [flatIndex_eq_dot, Int.zero_add,
        dot_permuteSource hp hjl _ (by simp [ndim])]

@[simp] theorem shape_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) :
    (a.permuteDims p hp).shape = permuteShape a.shape p := by
  unfold permuteDims
  exact shape_gatherCert ..

@[simp] theorem getElem_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim)
    (j : List Nat) (hj : InBounds j (a.permuteDims p hp).shape) :
    (a.permuteDims p hp)[j] =
      a[permuteSource p a.ndim j]'(inBounds_permuteSource hp (by simpa using hj)) :=
  getElem_gatherCert ..

/-- Permutes the axes of `a`, if `p` is a permutation of its axes. -/
def permuteDims? (a : NDArray α) (p : List Nat) : Option (NDArray α) :=
  if hp : IsPermutation p a.ndim then some (a.permuteDims p hp) else none

theorem isPermutation_reverse_range (n : Nat) : IsPermutation (List.range n).reverse n :=
  List.reverse_perm _

/-- Reverses the order of the axes, as NumPy's `a.T`. -/
def transpose (a : NDArray α) : NDArray α :=
  a.permuteDims (List.range a.ndim).reverse (isPermutation_reverse_range _)

/-- The permutation that swaps the last two of `n` axes. -/
def swapLastTwo (n : Nat) : List Nat := List.range (n - 2) ++ [n - 1, n - 2]

theorem isPermutation_swapLastTwo {n : Nat} (hn : 2 ≤ n) : IsPermutation (swapLastTwo n) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by lia⟩
  unfold IsPermutation swapLastTwo
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by lia]
  rw [show k + 2 = (k + 1) + 1 by lia, List.range_succ, List.range_succ, List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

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

theorem dot_eraseIdx : ∀ (k : Nat) (j : List Nat) (cs : List Int), k ≤ cs.length →
    j.length = cs.length + 1 → dot (j.eraseIdx k) cs = dot j (cs.insertIdx k 0)
  | 0, x :: js, cs, _, _ => by simp [List.insertIdx_zero]
  | k + 1, x :: js, c :: cs, hk, hl => by
    simp only [List.eraseIdx_cons_succ, List.insertIdx_succ_cons, dot_cons_cons]
    rw [dot_eraseIdx k js cs (by simpa using hk) (by simpa using hl)]
  | _, [], _, _, hl => by simp at hl
  | _ + 1, _ :: _, [], hk, _ => by simp at hk

/-- Inserts an axis of length `1` at position `k`. This is an affine gather. -/
@[specialize] def expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) : NDArray α :=
  a.gatherCert (a.shape.insertIdx k 1) (fun j => j.eraseIdx k) (fun _ hj => inBounds_eraseIdx hk hj)
    0 ((cstrides a.shape).insertIdx k 0)
    (by rw [List.length_insertIdx_of_le_length (by simpa [ndim] using hk),
      List.length_insertIdx_of_le_length hk]; simp)
    fun j hj => by
      have hl := hj.length_eq
      rw [List.length_insertIdx_of_le_length hk] at hl
      rw [flatIndex_eq_dot, Int.zero_add,
        dot_eraseIdx _ _ _ (by simpa [ndim] using hk) (by simpa using hl)]

/-- Inserts an axis of length `1` at position `k`, if `k ≤ a.ndim`. -/
def expandDims? (a : NDArray α) (k : Nat) : Option (NDArray α) :=
  if hk : k ≤ a.ndim then some (a.expandDims k hk) else none

@[simp] theorem shape_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) :
    (a.expandDims k hk).shape = a.shape.insertIdx k 1 := by
  simp [expandDims]

@[simp] theorem getElem_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.expandDims k hk).shape) :
    (a.expandDims k hk)[j] = a[j.eraseIdx k]'(inBounds_eraseIdx hk (by simpa using hj)) :=
  getElem_gatherCert ..

end NDArray

end Numeric
