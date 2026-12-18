/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
public import Numeric.NDArray.Manipulation.Impl
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation.Impl
import Numeric.Properties.NDArray.Manipulation.Impl

/-!
# Manipulation

Operations that move entries around without computing with them: `reshape`, `permuteDims`,
`transpose`, `matrixTranspose`, `expandDims`, `moveaxis` (`squeeze`, `flip` and `roll` are in
`Numeric.NDArray.Join`).

Each is specified as a gather: the entry of the result at `j` is the entry of the input at `g j`, for
an index map `g` (the corresponding `getElem_*` theorems). `gather` builds such an array entry by
entry. `reshape`, `permuteDims`, `transpose`, `gatherMid` and `gatherAxis` are specifications whose
code, in `Numeric.NDArray.Manipulation.Impl` and substituted by `@[csimp]` theorems, is faster:
`reshapeImpl` copies nothing, `permuteDimsImpl` and `transposeImpl` are affine gathers
(`gatherCert`), and `gatherAxisImpl` (replacing an axis by a gather along it) reads the axes before
and after it as two merged axes and copies contiguous blocks (`gatherMidImpl`, with the code
`Storage.gather3`). The index maps that the specifications and the code share are in
`Numeric.NDArray.Manipulation.Defs`.

Axis arguments are natural numbers here. The array API also accepts negative axes, counted from the
end: `normalizeAxis` converts them.
-/

public section

universe u v

namespace Numeric

open Shape

/-- Converts an axis given as in the array API, possibly negative and then counted from the end, to
an axis in `0, …, ndim - 1`. -/
@[expose] def normalizeAxis (ndim : Nat) (axis : Int) : Option Nat :=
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

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### Gather -/

/-- The array of shape `t` whose entry at `j` is the entry of `a` at `g j`. Specifications of
operations that move entries use it, so it is exposed: the kernel evaluates it. -/
@[expose, specialize] def gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) : NDArray α :=
  ofFn t fun j hj => a[g j]'(hg j hj)

/-! ### Gathers along an axis -/

/-- The array of shape `t` whose entries, in row-major order, are entries of `a`: entry
`(p * M + i) * B + b` is the entry of `a` at the row-major position `p * S + off i + b`. This is the
specification; the code is `gatherMidImpl` (`gatherMid_eq_gatherMidImpl`). -/
@[expose] noncomputable def gatherMid (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) : NDArray α :=
  ofFn t fun j hj =>
    a.toArray[flatIndex t j / (M * B) * S + (off (flatIndex t j % (M * B) / B)
      (Nat.div_lt_of_lt_mul' (Nat.mod_lt_of_lt_mul (ht ▸ flatIndex_lt hj)))).1 +
      flatIndex t j % (M * B) % B]'(by
        rw [size_toArray]; exact gatherMid_pos_lt hS off (ht ▸ flatIndex_lt hj))

/-- The code of `gatherMid` computes `gatherMid`. -/
@[csimp] theorem gatherMid_eq_gatherMidImpl : @gatherMid = @gatherMidImpl := by
  funext α _ a t P M B S ht hS off
  refine NDArray.ext (shape_gatherMidImpl a t P M B S ht hS off).symm fun j hj _ => ?_
  rw [getElem_gatherMidImpl]
  simp only [gatherMid, getElem_ofFn]

/-- Entry `(p * M + i) * B + b` of `gatherMid` is the entry of `a` at `p * S + off i + b`. -/
theorem getElem_toArray_gatherMid (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) {p i b : Nat} (hp : p < P) (hi : i < M)
    (hb : b < B) (h : (p * M + i) * B + b < (a.gatherMid t P M B S ht hS off).toArray.size) :
    (a.gatherMid t P M B S ht hS off).toArray[(p * M + i) * B + b] =
      a.toArray[p * S + (off i hi).1 + b]'(by
        rw [size_toArray]; have := Nat.mul_add_add_le_of_mul_le hS hp (off i hi).2; lia) := by
  have e : (a.gatherMid t P M B S ht hS off).toArray =
      (a.gatherMidImpl t P M B S ht hS off).toArray := by
    rw [gatherMid_eq_gatherMidImpl]
  simp only [e]
  exact Storage.getElem_toArray_gather3 a.buf P M B S (by rw [a.size_buf]; exact hS) off hp hi hb _

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

/-- Replaces the axis `k` of `a` by the axes `mid`, along which the entries are those of `a` at the
positions `σ i` of the axis `k`: the entry at `j₁ ++ j₂ ++ j₃` (`j₁` of length `k`, `j₂` of length
`mid.length`) is the entry of `a` at `j₁ ++ σ (flatIndex mid j₂) :: j₃`. This is the specification;
the code is `gatherAxisImpl` (`gatherAxis_eq_gatherAxisImpl`). -/
@[expose] noncomputable def gatherAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length)
    (mid t : Shape) (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) : NDArray α :=
  ofFn t fun j hj => a[j.take k ++ (σ (flatIndex mid ((j.drop k).take mid.length))
    (gatherAxis_mid_lt ht hk hj)).1 :: j.drop (k + mid.length)]'(
    gatherAxis_inBounds ht hk hj (σ _ _).2)

/-- The code of `gatherAxis` computes `gatherAxis`. -/
@[csimp] theorem gatherAxis_eq_gatherAxisImpl : @gatherAxis = @gatherAxisImpl := by
  funext α _ a k hk mid t ht σ
  refine NDArray.ext (shape_gatherAxisImpl a k hk mid t ht σ).symm fun j hj _ => ?_
  rw [getElem_gatherAxisImpl]
  simp only [gatherAxis, getElem_ofFn]

/-! ### Reshape -/

/-- Gives `a` the shape `s`, which must have as many entries: the array of shape `s` with the
entries of `a` in row-major order. This is the specification; the code, `reshapeImpl`, copies
nothing (`reshape_eq_reshapeImpl`). -/
@[expose] noncomputable def reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    NDArray α :=
  ofArray s a.toArray (by rw [size_toArray]; exact h.symm)

/-- The code of `reshape` computes `reshape`. -/
@[csimp] theorem reshape_eq_reshapeImpl : @reshape = @reshapeImpl := by
  funext α _ a s h
  exact ext_iff'.2 ⟨rfl, by rw [reshape, toArray_ofArray]; rfl⟩

@[simp] theorem toArray_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    (a.reshape s h).toArray = a.toArray := by
  rw [reshape, toArray_ofArray]

/-- Fills in the unknown axis, if any, of a shape given as in the array API: the axis given as `-1`.
As NumPy does, any negative length marks the unknown axis. -/
@[expose] def inferShape (size : Nat) (s : List Int) : Option Shape :=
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
@[expose] def reshape? (a : NDArray α) (s : List Int) : Option (NDArray α) :=
  match inferShape a.shape.size s with
  | none => none
  | some s' => if h : s'.size = a.shape.size then some (a.reshape s' h) else none

/-- The 1-dimensional array of the entries of `a`, in row-major order. -/
@[expose] def flatten (a : NDArray α) : NDArray α := a.reshape [a.shape.size] (by simp)

@[simp] theorem toArray_flatten (a : NDArray α) : a.flatten.toArray = a.toArray :=
  toArray_reshape ..

/-- Permutes the axes of `a`: axis `k` of the result is axis `p[k]` of `a`, so that the entry at `j`
is the entry of `a` at `permuteSource p a.ndim j`. This is the specification; the code is
`permuteDimsImpl` (`permuteDims_eq_permuteDimsImpl`). -/
@[expose] noncomputable def permuteDims (a : NDArray α) (p : List Nat)
    (hp : IsPermutation p a.ndim) : NDArray α :=
  a.gather (permuteShape a.shape p) (permuteSource p a.ndim) fun _ hj => inBounds_permuteSource hp hj

/-- The code of `permuteDims` computes `permuteDims`. -/
@[csimp] theorem permuteDims_eq_permuteDimsImpl : @permuteDims = @permuteDimsImpl := by
  funext α _ a p hp
  apply NDArray.ext (by simp only [permuteDims, permuteDimsImpl, gather, shape_ofFn]; exact (shape_gatherCert ..).symm)
  intro j _ _
  simp only [permuteDims, permuteDimsImpl, gather, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

/-- Permutes the axes of `a`, if `p` is a permutation of its axes. -/
@[expose] def permuteDims? (a : NDArray α) (p : List Nat) : Option (NDArray α) :=
  if hp : IsPermutation p a.ndim then some (a.permuteDims p hp) else none

/-- Reverses the order of the axes, as NumPy's `a.T`: the entry at `j` is the entry of `a` at
`j.reverse`. This is the specification; the code is `transposeImpl`
(`transpose_eq_transposeImpl`). -/
@[expose] noncomputable def transpose (a : NDArray α) : NDArray α :=
  a.gather a.shape.reverse List.reverse fun _ hj => by simpa using hj.reverse

/-- `transpose` reverses the order of the axes. -/
theorem transpose_eq (a : NDArray α) :
    a.transpose = a.permuteDims (List.range a.ndim).reverse (isPermutation_reverse_range _) := by
  apply NDArray.ext (by simp [transpose, permuteDims, gather, ndim, permuteShape_reverse_range])
  intro j hj _
  have hl : j.length = a.ndim := by
    simp only [transpose, gather, shape_ofFn] at hj
    rw [hj.length_eq, List.length_reverse]; rfl
  simp only [transpose, permuteDims, gather, getElem_ofFn]
  exact getElem_congr (permuteSource_reverse_range hl).symm _

/-- The code of `transpose` computes `transpose`. -/
@[csimp] theorem transpose_eq_transposeImpl : @transpose = @transposeImpl := by
  funext α _ a
  rw [transposeImpl, ← permuteDims_eq_permuteDimsImpl, transpose_eq]

/-- The permutation that swaps the last two of `n` axes. -/
@[expose] def swapLastTwo (n : Nat) : List Nat := List.range (n - 2) ++ [n - 1, n - 2]

theorem isPermutation_swapLastTwo {n : Nat} (hn : 2 ≤ n) : IsPermutation (swapLastTwo n) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by lia⟩
  unfold IsPermutation swapLastTwo
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by lia]
  rw [show k + 2 = (k + 1) + 1 by lia, List.range_succ, List.range_succ, List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

/-- Transposes the last two axes, as the array API's `matrix_transpose`. -/
@[expose] def matrixTranspose (a : NDArray α) (h : 2 ≤ a.ndim) : NDArray α :=
  a.permuteDims (swapLastTwo a.ndim) (isPermutation_swapLastTwo h)

/-- The permutation of `n` axes that moves axis `src` to position `dst`. -/
@[expose] def moveaxisPerm (n src dst : Nat) : List Nat :=
  ((List.range n).erase src).insertIdx dst src

/-- Moves axis `src` of `a` to position `dst`, keeping the other axes in order. Fails unless both
are axes of `a`, as NumPy's `moveaxis`. -/
@[expose] def moveaxis? (a : NDArray α) (src dst : Nat) : Option (NDArray α) :=
  if src < a.ndim ∧ dst < a.ndim then a.permuteDims? (moveaxisPerm a.ndim src dst) else none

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

theorem size_insertIdx_one {s : Shape} {k : Nat} (hk : k ≤ s.length) :
    Shape.size (s.insertIdx k 1) = s.size := by
  rw [List.insertIdx_eq_take_append_cons_drop hk, size_append, size_cons, Nat.one_mul, ← size_append,
    List.take_append_drop]

/-- Inserts an axis of length `1` at position `k`. The entries keep their row-major order: this is a
reshape, which copies nothing. -/
@[expose] def expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) : NDArray α :=
  a.reshape (a.shape.insertIdx k 1) (size_insertIdx_one hk)

/-- Inserts an axis of length `1` at position `k`, if `k ≤ a.ndim`. -/
@[expose] def expandDims? (a : NDArray α) (k : Nat) : Option (NDArray α) :=
  if hk : k ≤ a.ndim then some (a.expandDims k hk) else none

end NDArray

end Numeric
