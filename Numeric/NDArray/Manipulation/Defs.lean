/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Affine.Defs

/-!
# Index maps of the manipulation functions

The definitions that the specifications of `Numeric.NDArray.Manipulation` and their code
(`Numeric.NDArray.Manipulation.Impl`) share: permutations of the axes (`IsPermutation`), the index
map and the shape of `permuteDims` (`permuteSource`, `permuteShape`), and the bounds of the gathers
along an axis (`gatherMid_pos_lt`, `gatherAxis_mid_lt`, `gatherAxis_inBounds`).
-/

@[expose] public section

universe u v

namespace Numeric

open Shape

/-- `IsPermutation p n`: the list `p` is a permutation of `0, …, n - 1`. -/
def IsPermutation (p : List Nat) (n : Nat) : Prop := p.Perm (List.range n)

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

theorem isPermutation_reverse_range (n : Nat) : IsPermutation (List.range n).reverse n :=
  List.reverse_perm _

end NDArray

end Numeric
