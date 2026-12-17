/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine
public import Numeric.Spec.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# Manipulation

Operations that move entries around without computing with them: `reshape`, `permuteDims`,
`transpose`, `matrixTranspose`, `expandDims`, `moveaxis` (`squeeze`, `flip` and `roll` are in
`Numeric.NDArray.Join`).

Each is specified as a gather: the entry of the result at `j` is the entry of the input at `g j`, for
an index map `g` (the corresponding `getElem_*` theorems). `gather` builds such an array entry by
entry; the operations use faster kernels: `reshape` and `expandDims` copy nothing, `permuteDims` is
an affine gather (`gatherAffine`), and `gatherAxis` replaces an axis by a gather along it, copying
contiguous blocks (`Storage.gather3`).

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

/-- `IsPermutation p n`: the list `p` is a permutation of `0, …, n - 1`. -/
@[expose] def IsPermutation (p : List Nat) (n : Nat) : Prop := p.Perm (List.range n)

instance (p : List Nat) (n : Nat) : Decidable (IsPermutation p n) :=
  List.decidablePerm _ _

theorem IsPermutation.length_eq {p : List Nat} {n : Nat} (h : IsPermutation p n) : p.length = n := by
  simpa using List.Perm.length_eq h

theorem IsPermutation.mem {p : List Nat} {n : Nat} (h : IsPermutation p n) {m : Nat} (hm : m < n) :
    m ∈ p :=
  (List.Perm.mem_iff h).2 (List.mem_range.2 hm)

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

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### Gather -/

/-- The array of shape `t` whose entry at `j` is the entry of `a` at `g j`. -/
@[specialize] def gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) : NDArray α :=
  ofFn t fun j hj => a[g j]'(hg j hj)

/-! ### Gathers along an axis -/

/-- The array of shape `t` whose entries, in row-major order, are entries of `a` read by
`Storage.gather3`: entry `(p * M + i) * B + b` is the entry of `a` at the row-major position
`p * S + off i + b`. Each row of `B` entries is copied from a contiguous block of `a`. -/
@[specialize] def gatherMid (a : NDArray α) (t : Shape) (P M B S : Nat) (ht : t.size = P * (M * B))
    (hS : P * S ≤ a.shape.size) (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) : NDArray α where
  shape := t
  buf := Storage.gather3 a.buf P M B S (by rw [a.size_buf]; exact hS) off
  size_buf := by rw [Storage.size_gather3, ht]

end NDArray

theorem take_append_getElem_cons_drop {β : Type u} (s : List β) {k : Nat} (hk : k < s.length) :
    s.take k ++ s[k] :: s.drop (k + 1) = s := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

theorem insertIdx_eq_take_cons_drop {β : Type u} {x : β} :
    ∀ {l : List β} {k : Nat}, k ≤ l.length → l.insertIdx k x = l.take k ++ x :: l.drop k
  | l, 0, _ => by simp [List.insertIdx_zero]
  | a :: l, k + 1, h => by
    rw [List.insertIdx_succ_cons, insertIdx_eq_take_cons_drop (by simp at h; lia)]
    simp
  | [], _ + 1, h => by simp at h

theorem size_take_mul_drop {s : Shape} {k : Nat} (hk : k < s.length) :
    size (s.take k) * (s[k] * size (s.drop (k + 1))) = size s := by
  conv => rhs; rw [← take_append_getElem_cons_drop s hk]
  rw [size_append, size_cons]

theorem size_gatherAxis {s mid t : Shape} {k : Nat} (ht : t = s.take k ++ (mid ++ s.drop (k + 1))) :
    t.size = size (s.take k) * (size mid * size (s.drop (k + 1))) := by
  rw [ht, size_append, size_append]

theorem gatherAxis_off_bound {x n B : Nat} (hx : x < n) : x * B + B ≤ n * B := by
  have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hx)
  rwa [Nat.succ_mul] at this

namespace NDArray

variable {α : Type u} [Storage α]

/-- `gatherAxis`, with the number `B` of entries of the axes after `k` computed once. -/
@[specialize] def gatherAxisAux (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1))) (B : Nat)
    (hB : B = Shape.size (a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) : NDArray α :=
  if Shape.size (a.shape.take k) ≤ 1 then
    a.gatherMid t (Shape.size (a.shape.take k)) mid.size B (a.shape[k]'hk * B)
      (by rw [hB]; exact size_gatherAxis ht)
      (by rw [hB, size_take_mul_drop hk]; exact Nat.le_refl _)
      fun i hi => ⟨(σ i hi).1 * B, gatherAxis_off_bound (σ i hi).2⟩
  else
    -- Several slabs: the offsets are computed once, in a table.
    let tab := Array.ofFn fun i : Fin mid.size => (σ i i.2).1 * B
    a.gatherMid t (Shape.size (a.shape.take k)) mid.size B (a.shape[k]'hk * B)
      (by rw [hB]; exact size_gatherAxis ht)
      (by rw [hB, size_take_mul_drop hk]; exact Nat.le_refl _)
      fun i hi => ⟨tab[i]'(by simpa [tab] using hi), by
        simp only [tab, Array.getElem_ofFn]
        exact gatherAxis_off_bound (σ i hi).2⟩

/-- Replaces the axis `k` of `a` by the axes `mid`, along which the entries are those of `a` at the
positions `σ i` of the axis `k`: the entry at `j₁ ++ j₂ ++ j₃` (`j₁` of length `k`, `j₂` of length
`mid.length`) is the entry of `a` at `j₁ ++ σ (flatIndex mid j₂) :: j₃`. The axes before and after
`k` are read as two merged axes, so that each output row of the axes after `k` is a contiguous
copy. -/
@[specialize] def gatherAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) : NDArray α :=
  a.gatherAxisAux k hk mid t ht _ rfl σ

/-! ### Reshape -/

/-- Gives `a` the shape `s`, which must have as many entries. The entries keep their row-major
order. This copies nothing. -/
def reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) : NDArray α where
  shape := s
  buf := a.buf
  size_buf := by rw [a.size_buf, h]

@[simp] theorem toArray_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    (a.reshape s h).toArray = a.toArray := by rfl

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
def reshape? (a : NDArray α) (s : List Int) : Option (NDArray α) :=
  match inferShape a.shape.size s with
  | none => none
  | some s' => if h : s'.size = a.shape.size then some (a.reshape s' h) else none

/-- The 1-dimensional array of the entries of `a`, in row-major order. -/
def flatten (a : NDArray α) : NDArray α := a.reshape [a.shape.size] (by simp)

@[simp] theorem toArray_flatten (a : NDArray α) : a.flatten.toArray = a.toArray := by rfl

/-! ### Permuting axes -/

/-- The multi-index of the input of `permuteDims` that lands at the multi-index `j` of the result. -/
@[expose] def permuteSource (p : List Nat) (n : Nat) (j : List Nat) : List Nat :=
  (List.range n).map fun m => j.getD (p.idxOf m) 0

/-- The shape of `permuteDims`: axis `k` of the result is axis `p[k]` of the input. -/
@[expose] def permuteShape (s : Shape) (p : List Nat) : Shape := p.map fun k => s.getD k 0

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

/-- Permutes the axes of `a`, if `p` is a permutation of its axes. -/
def permuteDims? (a : NDArray α) (p : List Nat) : Option (NDArray α) :=
  if hp : IsPermutation p a.ndim then some (a.permuteDims p hp) else none

theorem isPermutation_reverse_range (n : Nat) : IsPermutation (List.range n).reverse n :=
  List.reverse_perm _

/-- Reverses the order of the axes, as NumPy's `a.T`. -/
def transpose (a : NDArray α) : NDArray α :=
  a.permuteDims (List.range a.ndim).reverse (isPermutation_reverse_range _)

/-- The permutation that swaps the last two of `n` axes. -/
@[expose] def swapLastTwo (n : Nat) : List Nat := List.range (n - 2) ++ [n - 1, n - 2]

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
@[expose] def moveaxisPerm (n src dst : Nat) : List Nat :=
  ((List.range n).erase src).insertIdx dst src

/-- Moves axis `src` of `a` to position `dst`, keeping the other axes in order. Fails unless both
are axes of `a`, as NumPy's `moveaxis`. -/
def moveaxis? (a : NDArray α) (src dst : Nat) : Option (NDArray α) :=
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
  rw [insertIdx_eq_take_cons_drop hk, size_append, size_cons, Nat.one_mul, ← size_append,
    List.take_append_drop]

/-- Inserts an axis of length `1` at position `k`. The entries keep their row-major order: this is a
reshape, which copies nothing. -/
def expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) : NDArray α :=
  a.reshape (a.shape.insertIdx k 1) (size_insertIdx_one hk)

/-- Inserts an axis of length `1` at position `k`, if `k ≤ a.ndim`. -/
def expandDims? (a : NDArray α) (k : Nat) : Option (NDArray α) :=
  if hk : k ≤ a.ndim then some (a.expandDims k hk) else none

end NDArray

end Numeric
