/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# Manipulation

Operations that move entries around without computing with them: `reshape`, `permuteDims`,
`transpose`, `matrixTranspose`, `expandDims`, `moveaxis` (`squeeze`, `flip` and `roll` are in
`Numeric.NDArray.Join`).

Each is specified as a gather: the entry of the result at `j` is the entry of the input at `g j`, for
an index map `g` (the corresponding `getElem_*` theorems). `gather` builds such an array entry by
entry; the operations use faster kernels: `reshape` and `expandDims` copy nothing, and `permuteDims`
and `transpose` are specifications whose code, substituted by `@[csimp]` theorems, is an affine
gather (`gatherAffine`). `gatherAxis` replaces an axis by a gather along it; it is a specification
too, whose code reads the axes before and after it as two merged axes and copies contiguous blocks
(`gatherMid`, with the code `Storage.gather3`).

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

theorem IsPermutation.lt_of_mem {p : List Nat} {n : Nat} (h : IsPermutation p n) {m : Nat}
    (hm : m ∈ p) : m < n :=
  List.mem_range.1 ((List.Perm.mem_iff h).1 hm)

/-- `dot` as a sum over positions. -/
theorem dot_eq_sum : ∀ (j : List Nat) (cs : List Int), j.length = cs.length →
    dot j cs = ((List.range j.length).map fun m => (j.getD m 0 : Int) * cs.getD m 0).sum
  | [], [], _ => by simp
  | x :: j, c :: cs, h => by
    rw [dot_cons_cons, dot_eq_sum j cs (by simpa using h), List.length_cons, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The reversed multi-index is a valid multi-index of the reversed shape. -/
theorem InBounds.reverse {i : List Nat} {s : Shape} (h : InBounds i s) :
    InBounds i.reverse s.reverse := by
  obtain ⟨hl, hlt⟩ := inBounds_iff.1 h
  refine inBounds_iff.2 ⟨by simp [hl], fun k hk => ?_⟩
  simp only [List.getElem_reverse]
  have := hlt (i.length - 1 - k) (by simp at hk; lia)
  simp only [hl] at this ⊢
  exact this

/-- The parts of a multi-index of `s₁ ++ (s₂ ++ s₃)`. -/
theorem InBounds.parts {s₁ s₂ s₃ : Shape} {j : List Nat} (hj : InBounds j (s₁ ++ (s₂ ++ s₃))) :
    InBounds (j.take s₁.length) s₁ ∧ InBounds ((j.drop s₁.length).take s₂.length) s₂ ∧
      InBounds (j.drop (s₁.length + s₂.length)) s₃ ∧
      j = j.take s₁.length ++ ((j.drop s₁.length).take s₂.length ++
        j.drop (s₁.length + s₂.length)) := by
  have hl := hj.length_eq
  simp only [List.length_append] at hl
  have e : j = j.take s₁.length ++ ((j.drop s₁.length).take s₂.length ++
      j.drop (s₁.length + s₂.length)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hj' := hj
  rw [e] at hj'
  have h1 : (j.take s₁.length).length = s₁.length := by simp; lia
  have h2 : ((j.drop s₁.length).take s₂.length).length = s₂.length := by simp; lia
  have hr := hj'.append_right h1
  exact ⟨hj'.append_left h1, hr.append_left h2, hr.append_right h2, e⟩

/-- The row-major position of a multi-index of `s₁ ++ (s₂ ++ s₃)`, from those of its parts. -/
theorem flatIndex_parts {s₁ s₂ s₃ : Shape} {j₁ j₂ j₃ : List Nat} (h₁ : j₁.length = s₁.length)
    (h₂ : j₂.length = s₂.length) :
    flatIndex (s₁ ++ (s₂ ++ s₃)) (j₁ ++ (j₂ ++ j₃)) =
      (flatIndex s₁ j₁ * Shape.size s₂ + flatIndex s₂ j₂) * Shape.size s₃ + flatIndex s₃ j₃ := by
  rw [flatIndex_append h₁, flatIndex_append h₂, size_append, Nat.add_mul, Nat.mul_assoc,
    Nat.add_assoc]

/-- The row-major position of `j₁ ++ x :: j₃` in `s`, with `j₁` of length `k`. -/
theorem flatIndex_take_cons_drop {s : Shape} {k : Nat} (hk : k < s.length) {j₁ j₃ : List Nat}
    (h₁ : j₁.length = k) {x : Nat} :
    flatIndex s (j₁ ++ x :: j₃) = flatIndex (s.take k) j₁ * (s[k] * size (s.drop (k + 1))) +
      x * size (s.drop (k + 1)) + flatIndex (s.drop (k + 1)) j₃ := by
  have hl : (s.take k).length = k := by simp; lia
  conv => lhs; rw [← List.take_append_getElem_cons_drop s hk]
  rw [flatIndex_append (by rw [h₁, hl]), flatIndex_cons_cons, size_cons, Nat.add_assoc]

theorem gatherAxis_mid_lt {s mid t : Shape} {k : Nat} (ht : t = s.take k ++ (mid ++ s.drop (k + 1)))
    (hk : k < s.length) {j : List Nat} (hj : InBounds j t) :
    flatIndex mid ((j.drop k).take mid.length) < mid.size := by
  rw [ht] at hj
  have hk' : (s.take k).length = k := by simp; lia
  have := hj.parts.2.1
  rw [hk'] at this
  exact flatIndex_lt this

theorem gatherAxis_inBounds {s mid t : Shape} {k : Nat} (ht : t = s.take k ++ (mid ++ s.drop (k + 1)))
    (hk : k < s.length) {j : List Nat} (hj : InBounds j t) {x : Nat} (hx : x < s[k]) :
    InBounds (j.take k ++ x :: j.drop (k + mid.length)) s := by
  rw [ht] at hj
  have hk' : (s.take k).length = k := by simp; lia
  obtain ⟨h1, -, h3, -⟩ := hj.parts
  rw [hk'] at h1 h3
  conv => rhs; rw [← List.take_append_getElem_cons_drop s hk]
  exact inBounds_append h1 ⟨hx, h3⟩

/-- The row-major position of entry `k < P * (M * B)` of `gatherMid` in its source: `p * S + off i + b`
for `k = (p * M + i) * B + b`. -/
theorem gatherMid_pos_lt {P M B S n : Nat} (hS : P * S ≤ n)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) {k : Nat} (hk : k < P * (M * B)) :
    k / (M * B) * S + (off (k % (M * B) / B) (Nat.div_lt_of_lt_mul' (Nat.mod_lt_of_lt_mul hk))).1 +
      k % (M * B) % B < n := by
  have := Nat.mul_add_add_le_of_mul_le hS (Nat.div_lt_of_lt_mul' hk)
    (off (k % (M * B) / B) (Nat.div_lt_of_lt_mul' (Nat.mod_lt_of_lt_mul hk))).2
  have := Nat.mod_lt_of_lt_mul (Nat.mod_lt_of_lt_mul hk)
  lia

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

/-- The code of `gatherMid`: `Storage.gather3`, which copies each row of `B` entries from a
contiguous block of `a`. -/
@[specialize] def gatherMidImpl (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) : NDArray α where
  shape := t
  buf := Storage.gather3 a.buf P M B S (by rw [a.size_buf]; exact hS) off
  size_buf := by rw [Storage.size_gather3, ht]

theorem shape_gatherMidImpl (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) :
    (a.gatherMidImpl t P M B S ht hS off).shape = t := by
  rfl

theorem getElem_gatherMidImpl (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) (j : List Nat)
    (hj : InBounds j (a.gatherMidImpl t P M B S ht hS off).shape) :
    (a.gatherMidImpl t P M B S ht hS off)[j] =
      a.toArray[flatIndex t j / (M * B) * S + (off (flatIndex t j % (M * B) / B)
        (Nat.div_lt_of_lt_mul' (Nat.mod_lt_of_lt_mul (ht ▸ flatIndex_lt (by rwa [shape_gatherMidImpl] at hj))))).1 +
        flatIndex t j % (M * B) % B]'(by
          rw [size_toArray]; exact gatherMid_pos_lt hS off (ht ▸ flatIndex_lt (by rwa [shape_gatherMidImpl] at hj))) := by
  rw [getElem_eq_toArray]
  simp only [toArray, gatherMidImpl, Storage.toArray_gather3, Array.getElem_ofFn]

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

theorem size_take_mul_drop {s : Shape} {k : Nat} (hk : k < s.length) :
    size (s.take k) * (s[k] * size (s.drop (k + 1))) = size s := by
  conv => rhs; rw [← List.take_append_getElem_cons_drop s hk]
  rw [size_append, size_cons]

theorem size_gatherAxis {s mid t : Shape} {k : Nat} (ht : t = s.take k ++ (mid ++ s.drop (k + 1))) :
    t.size = size (s.take k) * (size mid * size (s.drop (k + 1))) := by
  rw [ht, size_append, size_append]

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
      fun i hi => ⟨(σ i hi).1 * B, Nat.mul_add_le_mul_of_lt (σ i hi).2⟩
  else
    -- Several slabs: the offsets are computed once, in a table.
    let tab := Array.ofFn fun i : Fin mid.size => (σ i i.2).1 * B
    a.gatherMid t (Shape.size (a.shape.take k)) mid.size B (a.shape[k]'hk * B)
      (by rw [hB]; exact size_gatherAxis ht)
      (by rw [hB, size_take_mul_drop hk]; exact Nat.le_refl _)
      fun i hi => ⟨tab[i]'(by simpa [tab] using hi), by
        simp only [tab, Array.getElem_ofFn]
        exact Nat.mul_add_le_mul_of_lt (σ i hi).2⟩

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

/-- The code of `gatherAxis`: the axes before and after `k` are read as two merged axes, so that
each output row of the axes after `k` is a contiguous copy (`gatherMid`). -/
@[specialize] def gatherAxisImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) : NDArray α :=
  a.gatherAxisAux k hk mid t ht _ rfl σ

theorem shape_gatherAxisImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) :
    (a.gatherAxisImpl k hk mid t ht σ).shape = t := by
  unfold gatherAxisImpl gatherAxisAux
  split <;> rfl

theorem getElem_gatherAxisImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) (j : List Nat)
    (hj : InBounds j (a.gatherAxisImpl k hk mid t ht σ).shape) :
    (a.gatherAxisImpl k hk mid t ht σ)[j] =
      a[j.take k ++ (σ (flatIndex mid ((j.drop k).take mid.length))
        (gatherAxis_mid_lt ht hk (by simpa [shape_gatherAxisImpl] using hj))).1 ::
        j.drop (k + mid.length)]'(gatherAxis_inBounds ht hk
          (by simpa [shape_gatherAxisImpl] using hj) (σ _ _).2) := by
  have hj' : InBounds j t := by simpa [shape_gatherAxisImpl] using hj
  have hk' : (a.shape.take k).length = k := by
    simp only [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hk)
  have hjt := hj'
  rw [ht] at hjt
  obtain ⟨h1, h2, h3, e⟩ := hjt.parts
  rw [hk'] at h1 h2 h3 e
  rw [getElem_eq_toArray, getElem_eq_toArray]
  have hflat : flatIndex (a.gatherAxisImpl k hk mid t ht σ).shape j =
      (flatIndex (a.shape.take k) (j.take k) * mid.size + flatIndex mid ((j.drop k).take mid.length))
        * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + mid.length)) := by
    rw [shape_gatherAxisImpl, ht]
    conv => lhs; rw [e]
    exact flatIndex_parts (by rw [h1.length_eq]) h2.length_eq
  simp only [hflat, flatIndex_take_cons_drop hk (h1.length_eq.trans hk')]
  unfold gatherAxisImpl gatherAxisAux
  split
  · rw [getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
  · rw [getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
    simp only [Array.getElem_ofFn]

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

/-- The code of `reshape`: the buffer of `a`, with the shape `s`. -/
def reshapeImpl (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) : NDArray α where
  shape := s
  buf := a.buf
  size_buf := by rw [a.size_buf, h]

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

/-- The source multi-index of `permuteDims` has one coordinate per axis of the input. -/
@[simp] theorem length_permuteSource (p : List Nat) (n : Nat) (j : List Nat) :
    (permuteSource p n j).length = n := by
  simp [permuteSource]

/-- `permuteShape s p` has one axis per entry of `p`. -/
@[simp] theorem length_permuteShape (s : Shape) (p : List Nat) :
    (permuteShape s p).length = p.length := by
  simp [permuteShape]

/-- Axis `k` of the result of `permuteDims` is axis `p[k]` of the input: the coordinate `p[k]` of
`permuteSource p n j` is `j[k]`. -/
theorem getElem_permuteSource {p : List Nat} {n : Nat} (hp : IsPermutation p n) {j : List Nat}
    (hj : j.length = n) {k : Nat} (hk : k < p.length) :
    (permuteSource p n j)[p[k]]'(by
      rw [length_permuteSource]; exact hp.lt_of_mem (List.getElem_mem hk)) =
      j[k]'(by rw [hj, ← hp.length_eq]; exact hk) := by
  have hm : p[k] < n := hp.lt_of_mem (List.getElem_mem hk)
  simp only [permuteSource, List.getElem_map, List.getElem_range,
    hp.nodup.idxOf_getElem k hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k < j.length by rw [hj, ← hp.length_eq]; exact hk),
    Option.getD_some]

/-- `permuteSource p n j` is the multi-index `i` of length `n` whose coordinate `p[k]` is `j[k]` for
each `k`. -/
theorem permuteSource_eq_of {p : List Nat} {n : Nat} (hp : IsPermutation p n) {j i : List Nat}
    (hj : j.length = n) (hi : i.length = n)
    (h : ∀ k (hk : k < p.length), i[p[k]]'(by rw [hi]; exact hp.lt_of_mem (List.getElem_mem hk)) =
      j[k]'(by rw [hj, ← hp.length_eq]; exact hk)) :
    permuteSource p n j = i := by
  apply List.ext_getElem (by simp [hi])
  intro m h₁ h₂
  have hm : m < n := by simpa using h₁
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hp.mem hm)
  rw [getElem_permuteSource hp hj hk, h k hk]

/-- The axes of `permuteShape s p` are the axes `p[k]` of `s`. -/
theorem getElem_permuteShape (s : Shape) (p : List Nat) (k : Nat)
    (hk : k < (permuteShape s p).length) :
    (permuteShape s p)[k] = s.getD (p[k]'(by simpa using hk)) 0 := by
  simp [permuteShape]

/-- The source multi-index of `transpose`: the reversed multi-index. -/
theorem permuteSource_reverse_range {n : Nat} {j : List Nat} (hj : j.length = n) :
    permuteSource (List.range n).reverse n j = j.reverse :=
  permuteSource_eq_of (List.reverse_perm _) hj (by simp [hj]) fun k hk => by
    simp only [List.getElem_reverse, List.getElem_range, List.length_range]
    congr 1
    simp at hk
    lia

/-- The shape of `transpose`: the reversed shape. -/
theorem permuteShape_reverse_range (s : Shape) :
    permuteShape s (List.range s.length).reverse = s.reverse := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  have hk : k < s.length := by simpa using h₂
  rw [getElem_permuteShape, List.getElem_reverse]
  simp only [List.getElem_reverse, List.getElem_range, List.length_range]
  rw [← List.getElem_eq_getD (h := by lia) _]

/-- Permutes the axes of `a`: axis `k` of the result is axis `p[k]` of `a`, so that the entry at `j`
is the entry of `a` at `permuteSource p a.ndim j`. This is the specification; the code is
`permuteDimsImpl` (`permuteDims_eq_permuteDimsImpl`). -/
@[expose] noncomputable def permuteDims (a : NDArray α) (p : List Nat)
    (hp : IsPermutation p a.ndim) : NDArray α :=
  a.gather (permuteShape a.shape p) (permuteSource p a.ndim) fun _ hj => inBounds_permuteSource hp hj

/-- `permuteDims` as an affine gather, computed row by row. -/
@[specialize] def permuteDimsImpl (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) :
    NDArray α :=
  a.gatherCert (permuteShape a.shape p) (permuteSource p a.ndim)
    (fun _ hj => inBounds_permuteSource hp hj) 0 (p.map fun k => (cstrides a.shape).getD k 0)
    length_permStrides fun j hj => by
      have hjl : j.length = a.ndim := by
        rw [hj.length_eq]; simp [permuteShape, hp.length_eq]
      rw [flatIndex_eq_dot, Int.zero_add,
        dot_permuteSource hp hjl _ (by simp [ndim])]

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

theorem isPermutation_reverse_range (n : Nat) : IsPermutation (List.range n).reverse n :=
  List.reverse_perm _

/-- Reverses the order of the axes, as NumPy's `a.T`: the entry at `j` is the entry of `a` at
`j.reverse`. This is the specification; the code is `transposeImpl`
(`transpose_eq_transposeImpl`). -/
@[expose] noncomputable def transpose (a : NDArray α) : NDArray α :=
  a.gather a.shape.reverse List.reverse fun _ hj => by simpa using hj.reverse

/-- `transpose` as `permuteDimsImpl` with the axes in reverse order. -/
def transposeImpl (a : NDArray α) : NDArray α :=
  a.permuteDimsImpl (List.range a.ndim).reverse (isPermutation_reverse_range _)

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
