/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation
import all Numeric.NDArray.Manipulation
public import Numeric.Spec.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# Properties of `Numeric.NDArray.Manipulation`

The theorems about the definitions of `Numeric.NDArray.Manipulation`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Manipulation`.

## Main theorems

* `getElem_gather`, `getElem_gatherAxis`: the entries of the gathers.
* `getElem_reshape`, `getElem_flatten`: reshaping keeps the row-major order.
* `reshape?_eq_some_iff`: `reshape? s` succeeds exactly on a valid shape (`ReshapeValid`: at most
  one negative entry, as NumPy's `-1`, and matching sizes), and gives `a` the shape
  `inferredShape` (`size_inferredShape`) with the same entries in row-major order
  (`getElem_of_reshape?_eq_some`).
* `getElem_permuteDims`: axis `k` of the result is axis `p[k]` of the input; `permuteSource_eq_of`
  characterizes the source multi-index.
* `shape_transpose`, `getElem_transpose`, `shape_matrixTranspose`, `getElem_matrixTranspose`: the
  reversed axes, and the last two axes exchanged.
* `isSome_moveaxis?`, `shape_of_moveaxis?_eq_some`, `getElem_of_moveaxis?_eq_some`: `moveaxis?`
  moves axis `src` to position `dst`, keeping the other axes in order.
* `getElem_expandDims`, `isSome_expandDims?`, `getElem_of_expandDims?_eq_some`: inserting an axis
  of length `1`.
-/

public section


universe u v

namespace Numeric

open Shape

theorem IsPermutation.lt_of_mem {p : List Nat} {n : Nat} (h : IsPermutation p n) {m : Nat}
    (hm : m ∈ p) : m < n :=
  List.mem_range.1 ((List.Perm.mem_iff h).1 hm)

theorem map_getD_range (p : List Nat) : (List.range p.length).map (fun k => p.getD k 0) = p := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- A natural number below `n` is an axis of an array with `n` axes. -/
theorem normalizeAxis_of_lt {n k : Nat} (h : k < n) : normalizeAxis n (k : Int) = some k := by
  simp [normalizeAxis, h]

private theorem getD_eq_getElem_of_lt {l : List Nat} {k : Nat} (h : k < l.length) :
    l.getD k 0 = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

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
  conv => lhs; rw [← take_append_getElem_cons_drop s hk]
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
  conv => rhs; rw [← take_append_getElem_cons_drop s hk]
  exact inBounds_append h1 ⟨hx, h3⟩

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) : (a.gather t g hg).shape = t := by rfl

@[simp] theorem getElem_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (j : List Nat)
    (hj : InBounds j (a.gather t g hg).shape) : (a.gather t g hg)[j] = a[g j]'(hg j (by simpa using hj)) := by
  simp [gather]

@[simp] theorem shape_gatherMid (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) :
    (a.gatherMid t P M B S ht hS off).shape = t := by rfl

/-- Entry `(p * M + i) * B + b` of `gatherMid` is the entry of `a` at `p * S + off i + b`. -/
theorem getElem_toArray_gatherMid (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) {p i b : Nat} (hp : p < P) (hi : i < M)
    (hb : b < B) (h : (p * M + i) * B + b < (a.gatherMid t P M B S ht hS off).toArray.size) :
    (a.gatherMid t P M B S ht hS off).toArray[(p * M + i) * B + b] =
      a.toArray[p * S + (off i hi).1 + b]'(by
        rw [size_toArray]; have := slab_bound hS hp (off i hi).2; lia) :=
  Storage.getElem_toArray_gather3 a.buf P M B S (by rw [a.size_buf]; exact hS) off hp hi hb h

@[simp] theorem shape_gatherAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) :
    (a.gatherAxis k hk mid t ht σ).shape = t := by
  unfold gatherAxis gatherAxisAux
  split <;> rfl

/-- The entry of `gatherAxis` at `j₁ ++ j₂ ++ j₃` is the entry of `a` at
`j₁ ++ σ (flatIndex mid j₂) :: j₃`. -/
theorem getElem_gatherAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) (j : List Nat)
    (hj : InBounds j (a.gatherAxis k hk mid t ht σ).shape) :
    (a.gatherAxis k hk mid t ht σ)[j] =
      a[j.take k ++ (σ (flatIndex mid ((j.drop k).take mid.length))
        (gatherAxis_mid_lt ht hk (by simpa using hj))).1 :: j.drop (k + mid.length)]'(
        gatherAxis_inBounds ht hk (by simpa using hj) (σ _ _).2) := by
  have hj' : InBounds j t := by simpa using hj
  have hk' : (a.shape.take k).length = k := by simp only [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hk)
  have hjt := hj'
  rw [ht] at hjt
  obtain ⟨h1, h2, h3, e⟩ := hjt.parts
  rw [hk'] at h1 h2 h3 e
  rw [getElem_eq_toArray, getElem_eq_toArray]
  have hflat : flatIndex (a.gatherAxis k hk mid t ht σ).shape j =
      (flatIndex (a.shape.take k) (j.take k) * mid.size + flatIndex mid ((j.drop k).take mid.length))
        * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + mid.length)) := by
    rw [shape_gatherAxis, ht]
    conv => lhs; rw [e]
    exact flatIndex_parts (by rw [h1.length_eq]) h2.length_eq
  simp only [hflat, flatIndex_take_cons_drop hk (h1.length_eq.trans hk')]
  unfold gatherAxis gatherAxisAux
  split
  · rw [getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
  · rw [getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
    simp only [Array.getElem_ofFn]

@[simp] theorem shape_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    (a.reshape s h).shape = s := by rfl

theorem getElem_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) (j : List Nat)
    (hj : InBounds j (a.reshape s h).shape) :
    (a.reshape s h)[j] =
      a[unflattenIndex a.shape (flatIndex s j)]'(inBounds_unflattenIndex (h ▸ flatIndex_lt (by simpa using hj))) := by
  have hj' : InBounds j s := hj
  have hk : flatIndex s j < a.shape.size := h ▸ flatIndex_lt hj'
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [toArray_reshape, shape_reshape, flatIndex_unflattenIndex hk]

/-- The entry of a reshape at `j` is the entry of `a` at any multi-index `i` with the same row-major
position. -/
theorem getElem_reshape_of_flatIndex_eq (a : NDArray α) (s : Shape) (h : s.size = a.shape.size)
    (j : List Nat) (hj : InBounds j (a.reshape s h).shape) {i : List Nat} (hi : InBounds i a.shape)
    (he : flatIndex s j = flatIndex a.shape i) : (a.reshape s h)[j] = a[i] := by
  rw [getElem_reshape]
  exact getElem_congr (by rw [he, unflattenIndex_flatIndex hi]) _

/-! ### `reshape?` -/

/-- The product of the nonnegative entries of `s`: the number of entries of the known axes of a
shape given as in the array API. -/
@[expose] def knownSize (s : List Int) : Nat := ((s.filter (0 ≤ ·)).map Int.toNat).prod

/-- The shape `s`, given as in the array API, for an array of `n` entries: each negative entry is
replaced by `n / knownSize s`, the others are kept. This is the shape that `reshape?` gives. -/
@[expose] def inferredShape (n : Nat) (s : List Int) : Shape :=
  s.map fun d => if d < 0 then n / knownSize s else d.toNat

/-- `s`, given as in the array API, is a valid new shape for an array of `n` entries, as NumPy
checks it: either its entries are nonnegative with product `n`, or exactly one of them is negative
(the axis to infer, `-1` in the array API) and the product of the others is a nonzero divisor of
`n`. -/
@[expose] def ReshapeValid (n : Nat) (s : List Int) : Prop :=
  (s.countP (· < 0) = 0 ∧ knownSize s = n) ∨
    (s.countP (· < 0) = 1 ∧ knownSize s ≠ 0 ∧ knownSize s ∣ n)

instance (n : Nat) (s : List Int) : Decidable (ReshapeValid n s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The number of entries of `s` with its negative entries replaced by `q`: `q` once per negative
entry, times the product of the other entries. -/
theorem size_map_ite_neg (q : Nat) : ∀ s : List Int,
    Shape.size (s.map fun d => if d < 0 then q else d.toNat) = q ^ s.countP (· < 0) * knownSize s
  | [] => by simp [knownSize, Shape.size]
  | d :: s => by
    have ih := size_map_ite_neg q s
    unfold knownSize at ih ⊢
    by_cases hd : d < 0
    · have hd' : ¬ 0 ≤ d := by lia
      simp only [List.map_cons, size_cons, hd, ↓reduceIte, ih, List.countP_cons, decide_true,
        List.filter_cons, hd', decide_false, Bool.false_eq_true, Nat.pow_succ]
      rw [Nat.mul_comm (q ^ _) q, Nat.mul_assoc]
    · have hd' : 0 ≤ d := by lia
      simp only [List.map_cons, size_cons, hd, ↓reduceIte, ih, List.countP_cons, decide_false,
        List.filter_cons, hd', decide_true, Bool.false_eq_true, Nat.add_zero, List.prod_cons]
      rw [Nat.mul_left_comm]

/-- Without a negative entry, the inferred shape is `s` itself. -/
theorem inferredShape_of_countP_eq_zero {n : Nat} {s : List Int} (h : s.countP (· < 0) = 0) :
    inferredShape n s = s.map Int.toNat := by
  rw [List.countP_eq_zero] at h
  apply List.map_congr_left
  intro d hd
  have := h d hd
  simp only [decide_eq_true_eq] at this
  simp [this]

/-- The inferred shape has `n` entries. -/
theorem size_inferredShape {n : Nat} {s : List Int} (h : ReshapeValid n s) :
    (inferredShape n s).size = n := by
  unfold inferredShape
  rw [size_map_ite_neg]
  rcases h with ⟨h0, hk⟩ | ⟨h1, -, hd⟩
  · rw [h0, Nat.pow_zero, Nat.one_mul, hk]
  · rw [h1, Nat.pow_one, Nat.div_mul_cancel hd]

/-- `inferShape n s` succeeds when `s` has no negative entry, or a single one and the product of the
others is a nonzero divisor of `n`; it then returns `inferredShape n s`. -/
theorem inferShape_eq_some_iff {n : Nat} {s : List Int} {t : Shape} :
    inferShape n s = some t ↔ (s.countP (· < 0) = 0 ∨
      (s.countP (· < 0) = 1 ∧ knownSize s ≠ 0 ∧ knownSize s ∣ n)) ∧ t = inferredShape n s := by
  unfold inferShape
  split
  · rename_i h0
    simp only [Option.some.injEq, h0, true_or, true_and, inferredShape_of_countP_eq_zero h0]
    exact eq_comm
  · rename_i h1
    simp only [h1, Nat.one_ne_zero, false_or, true_and, Nat.dvd_iff_mod_eq_zero]
    split
    · rename_i hc
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨⟨hc.1, hc.2⟩, rfl⟩
      · rintro ⟨-, rfl⟩; rfl
    · rename_i hc
      simp only [reduceCtorEq, false_iff, not_and]
      intro h; exact absurd h hc
  · rename_i c h0 h1
    simp only [reduceCtorEq, false_iff, not_and]
    intro h
    rcases h with h | h
    · exact absurd h h0
    · exact absurd h.1 h1

/-- `reshape?` succeeds exactly on valid shapes (`ReshapeValid`), and then gives `a` the inferred
shape. -/
theorem reshape?_eq {a : NDArray α} {s : List Int} (h : ReshapeValid a.shape.size s) :
    a.reshape? s = some (a.reshape (inferredShape a.shape.size s) (size_inferredShape h)) := by
  have hi : inferShape a.shape.size s = some (inferredShape a.shape.size s) := by
    rw [inferShape_eq_some_iff]
    refine ⟨?_, rfl⟩
    rcases h with ⟨h0, -⟩ | h1
    · exact Or.inl h0
    · exact Or.inr h1
  unfold reshape?
  rw [hi]
  simp only [size_inferredShape h, ↓reduceDIte]

/-- `reshape?` fails on an invalid shape. -/
theorem reshape?_eq_none {a : NDArray α} {s : List Int} (h : ¬ ReshapeValid a.shape.size s) :
    a.reshape? s = none := by
  unfold reshape?
  split
  · rfl
  · rename_i t ht
    rw [inferShape_eq_some_iff] at ht
    obtain ⟨hc, rfl⟩ := ht
    split
    · rename_i hsz
      refine absurd ?_ h
      rcases hc with h0 | h1
      · left
        refine ⟨h0, ?_⟩
        rw [← hsz, inferredShape_of_countP_eq_zero h0]
        unfold knownSize
        rw [List.filter_eq_self.2]
        · rfl
        · intro d hd
          rw [List.countP_eq_zero] at h0
          have := h0 d hd
          simp only [decide_eq_true_eq] at this ⊢
          lia
      · exact Or.inr h1
    · rfl

/-- `reshape?` succeeds exactly when the shape is valid, as in NumPy. -/
theorem isSome_reshape? (a : NDArray α) (s : List Int) :
    (a.reshape? s).isSome ↔ ReshapeValid a.shape.size s := by
  by_cases h : ReshapeValid a.shape.size s
  · simp [reshape?_eq h, h]
  · simp [reshape?_eq_none h, h]

/-- `reshape?` succeeds exactly on a valid shape, and its result has the inferred shape and the
entries of `a` in the same row-major order. -/
theorem reshape?_eq_some_iff {a b : NDArray α} {s : List Int} :
    a.reshape? s = some b ↔ ReshapeValid a.shape.size s ∧ b.shape = inferredShape a.shape.size s ∧
      b.toArray = a.toArray := by
  constructor
  · intro hb
    have h : ReshapeValid a.shape.size s := (isSome_reshape? a s).1 (by rw [hb]; rfl)
    rw [reshape?_eq h, Option.some.injEq] at hb
    subst hb
    exact ⟨h, rfl, rfl⟩
  · rintro ⟨h, hs, ht⟩
    rw [reshape?_eq h, Option.some.injEq]
    exact ext_iff'.2 ⟨hs.symm, ht.symm⟩

/-- The shape of the result of `reshape? s` is `s` with its negative entry, if any, inferred. -/
theorem shape_of_reshape?_eq_some {a b : NDArray α} {s : List Int} (h : a.reshape? s = some b) :
    b.shape = inferredShape a.shape.size s :=
  (reshape?_eq_some_iff.1 h).2.1

/-- The result of `reshape?` has as many entries as `a`. -/
theorem size_shape_of_reshape?_eq_some {a b : NDArray α} {s : List Int} (h : a.reshape? s = some b) :
    b.shape.size = a.shape.size := by
  rw [shape_of_reshape?_eq_some h, size_inferredShape (reshape?_eq_some_iff.1 h).1]

/-- The entry of the result of `reshape?` at `j` is the entry of `a` at the same row-major
position. -/
theorem getElem_of_reshape?_eq_some {a b : NDArray α} {s : List Int} (h : a.reshape? s = some b)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = a[unflattenIndex a.shape (flatIndex b.shape j)]'(inBounds_unflattenIndex
      (size_shape_of_reshape?_eq_some h ▸ flatIndex_lt hj)) := by
  have hv := (reshape?_eq_some_iff.1 h).1
  rw [reshape?_eq hv, Option.some.injEq] at h
  subst h
  exact getElem_reshape ..

@[simp] theorem shape_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) :
    (a.permuteDims p hp).shape = permuteShape a.shape p := by
  unfold permuteDims
  exact shape_gatherCert ..

@[simp] theorem getElem_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim)
    (j : List Nat) (hj : InBounds j (a.permuteDims p hp).shape) :
    (a.permuteDims p hp)[j] =
      a[permuteSource p a.ndim j]'(inBounds_permuteSource hp (by simpa using hj)) :=
  getElem_gatherCert ..

/-- `transpose` reverses the order of the axes. -/
theorem transpose_eq (a : NDArray α) :
    a.transpose = a.permuteDims (List.range a.ndim).reverse (isPermutation_reverse_range _) := by
  rfl

/-- `matrixTranspose` swaps the last two axes. -/
theorem matrixTranspose_eq (a : NDArray α) (h : 2 ≤ a.ndim) :
    a.matrixTranspose h = a.permuteDims (swapLastTwo a.ndim) (isPermutation_swapLastTwo h) := by
  rfl

/-! ### Permutations of the axes -/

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

/-- `permuteDims?` on a permutation of the axes is `permuteDims`. -/
theorem permuteDims?_eq {a : NDArray α} {p : List Nat} (hp : IsPermutation p a.ndim) :
    a.permuteDims? p = some (a.permuteDims p hp) := by
  simp [permuteDims?, hp]

/-- `permuteDims?` succeeds exactly on permutations of the axes. -/
theorem isSome_permuteDims? (a : NDArray α) (p : List Nat) :
    (a.permuteDims? p).isSome ↔ IsPermutation p a.ndim := by
  unfold permuteDims?
  split <;> simp_all

/-! ### `transpose` and `matrixTranspose` -/

/-- The source multi-index of `transpose`: the reversed multi-index. -/
theorem permuteSource_reverse_range {n : Nat} {j : List Nat} (hj : j.length = n) :
    permuteSource (List.range n).reverse n j = j.reverse :=
  permuteSource_eq_of (isPermutation_reverse_range n) hj (by simp [hj]) fun k hk => by
    simp only [List.getElem_reverse, List.getElem_range, List.length_range]
    congr 1
    simp at hk
    lia

/-- `transpose` reverses the shape. -/
@[simp] theorem shape_transpose (a : NDArray α) : a.transpose.shape = a.shape.reverse := by
  rw [transpose_eq, shape_permuteDims]
  apply List.ext_getElem (by simp [ndim])
  intro k h₁ h₂
  have hk : k < a.shape.length := by simpa using h₂
  rw [getElem_permuteShape, List.getElem_reverse]
  simp only [List.getElem_reverse, List.getElem_range, List.length_range, ndim]
  rw [getD_eq_getElem_of_lt (by lia)]

/-- The entry of `transpose` at `j` is the entry of `a` at the reversed multi-index. -/
@[simp] theorem getElem_transpose (a : NDArray α) (j : List Nat) (hj : InBounds j a.transpose.shape) :
    a.transpose[j] = a[j.reverse]'(by
      rw [shape_transpose] at hj
      simpa using hj.reverse) := by
  have hl : j.length = a.ndim := by rw [hj.length_eq, shape_transpose, List.length_reverse]; rfl
  rw [getElem_of_eq (transpose_eq a), getElem_permuteDims]
  exact getElem_congr (permuteSource_reverse_range hl) _

/-- `swapLastTwo n` lists `n` axes. -/
theorem length_swapLastTwo {n : Nat} (hn : 2 ≤ n) : (swapLastTwo n).length = n := by
  simp [swapLastTwo]; lia

/-- The entries of `swapLastTwo n`: `0, …, n - 3`, then `n - 1` and `n - 2`. -/
theorem getElem_swapLastTwo {n k : Nat} (hn : 2 ≤ n) (hk : k < (swapLastTwo n).length) :
    (swapLastTwo n)[k] = if k < n - 2 then k else if k = n - 2 then n - 1 else n - 2 := by
  have hk' : k < n := by rwa [length_swapLastTwo hn] at hk
  simp only [swapLastTwo, List.getElem_append]
  split
  · rename_i h
    simp only [List.length_range] at h
    simp [h]
  · rename_i h
    simp only [List.length_range] at h
    by_cases h2 : k = n - 2
    · subst h2; simp
    · have : k - (n - 2) = 1 := by lia
      simp [h, h2, this]

/-- A list with its last two entries exchanged. -/
theorem getElem_take_append_swap {l : List Nat} (hl : 2 ≤ l.length) {m : Nat}
    (hm : m < (l.take (l.length - 2) ++ [l[l.length - 1], l[l.length - 2]]).length) :
    (l.take (l.length - 2) ++ [l[l.length - 1], l[l.length - 2]])[m] =
      if h : m < l.length - 2 then l[m] else if m = l.length - 2 then l[l.length - 1]
      else l[l.length - 2] := by
  rw [List.getElem_append]
  split
  · rename_i h
    have h' : m < l.length - 2 := by simpa [show min (l.length - 2) l.length = l.length - 2 by lia] using h
    simp [h']
  · rename_i h
    have h' : ¬ m < l.length - 2 := by simpa [show min (l.length - 2) l.length = l.length - 2 by lia] using h
    simp only [List.length_take, show min (l.length - 2) l.length = l.length - 2 by lia] at hm h ⊢
    by_cases h2 : m = l.length - 2
    · subst h2; simp
    · have : m - (l.length - 2) = 1 := by simp at hm; lia
      simp [h', h2, this]

/-- Exchanging the last two entries of a list keeps its length. -/
theorem length_take_append_swap {l : List Nat} (hl : 2 ≤ l.length) :
    (l.take (l.length - 2) ++ [l[l.length - 1], l[l.length - 2]]).length = l.length := by
  simp; lia

/-- The shape of `matrixTranspose`: the last two lengths exchanged. -/
@[simp] theorem shape_matrixTranspose (a : NDArray α) (h : 2 ≤ a.ndim) :
    (a.matrixTranspose h).shape =
      a.shape.take (a.shape.length - 2) ++ [a.shape[a.shape.length - 1]'(by simp [ndim] at h; lia),
        a.shape[a.shape.length - 2]'(by simp [ndim] at h; lia)] := by
  have h' : 2 ≤ a.shape.length := h
  rw [matrixTranspose_eq, shape_permuteDims]
  apply List.ext_getElem
  · rw [length_permuteShape, length_swapLastTwo h]
    exact (length_take_append_swap h').symm
  · intro k h₁ h₂
    rw [getElem_permuteShape]
    simp only [ndim] at h₂ ⊢
    rw [getElem_take_append_swap h']
    simp only [getElem_swapLastTwo h']
    have hk : k < a.shape.length := by rw [length_take_append_swap h'] at h₂; exact h₂
    by_cases h1 : k < a.shape.length - 2
    · simp [h1, List.getElem?_eq_getElem hk]
    · by_cases h2 : k = a.shape.length - 2
      · simp [h2, List.getElem?_eq_getElem (show a.shape.length - 1 < a.shape.length by lia)]
      · simp [h1, h2, List.getElem?_eq_getElem (show a.shape.length - 2 < a.shape.length by lia)]

/-- The source multi-index of `matrixTranspose`: the last two coordinates exchanged. -/
theorem permuteSource_swapLastTwo {n : Nat} (hn : 2 ≤ n) {j : List Nat} (hj : j.length = n) :
    permuteSource (swapLastTwo n) n j =
      j.take (j.length - 2) ++ [j[j.length - 1]'(by lia), j[j.length - 2]'(by lia)] := by
  have hj2 : 2 ≤ j.length := by lia
  refine permuteSource_eq_of (isPermutation_swapLastTwo hn) hj
    ((length_take_append_swap hj2).trans hj) fun k hk => ?_
  have hk' : k < n := by rwa [length_swapLastTwo hn] at hk
  rw [getElem_take_append_swap hj2]
  simp only [getElem_swapLastTwo hn, hj]
  by_cases h1 : k < n - 2
  · simp [h1]
  · by_cases h2 : k = n - 2
    · subst h2; simp [show ¬ n - 1 < n - 2 by lia, show n - 1 ≠ n - 2 by lia]
    · have h3 : k = n - 1 := by lia
      subst h3
      simp [show ¬ n - 1 < n - 2 by lia, show n - 1 ≠ n - 2 by lia]

/-- The entry of `matrixTranspose` at `j` is the entry of `a` at `j` with its last two coordinates
exchanged. -/
@[simp] theorem getElem_matrixTranspose (a : NDArray α) (h : 2 ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.matrixTranspose h).shape) :
    (a.matrixTranspose h)[j] = a[j.take (j.length - 2) ++ [j[j.length - 1]'(by
        have := hj.length_eq; simp [ndim] at this h; lia), j[j.length - 2]'(by
        have := hj.length_eq; simp [ndim] at this h; lia)]]'(by
        have hl : j.length = a.ndim := by
          rw [hj.length_eq, shape_matrixTranspose, length_take_append_swap h]; rfl
        have := inBounds_permuteSource (s := a.shape) (isPermutation_swapLastTwo (n := a.shape.length) h)
          (by simpa [matrixTranspose_eq, ndim] using hj)
        rwa [permuteSource_swapLastTwo (n := a.shape.length) h hl] at this) := by
  have hl : j.length = a.ndim := by
    rw [hj.length_eq, shape_matrixTranspose, length_take_append_swap h]; rfl
  rw [getElem_of_eq (matrixTranspose_eq a h), getElem_permuteDims]
  exact getElem_congr (permuteSource_swapLastTwo h hl) _

/-! ### `moveaxis` -/

/-- Erasing `src < n` from `0, …, n - 1` removes the entry at position `src`. -/
theorem erase_range_eq_eraseIdx {n src : Nat} (hs : src < n) :
    (List.range n).erase src = (List.range n).eraseIdx src :=
  List.erase_eq_eraseIdx_of_idxOf (by
    have := List.nodup_range.idxOf_getElem (xs := List.range n) src (by simpa using hs)
    simpa using this)

/-- `moveaxisPerm n src dst` lists `n` axes when `src` and `dst` are axes. -/
theorem length_moveaxisPerm {n src dst : Nat} (hs : src < n) (hd : dst < n) :
    (moveaxisPerm n src dst).length = n := by
  simp only [moveaxisPerm, List.length_insertIdx, List.length_erase, List.mem_range, hs,
    ↓reduceIte, List.length_range]
  split <;> lia

/-- The axis `k` of the result of `moveaxis` is axis `src` of the input at `k = dst`, and otherwise
the next axis of the input other than `src`. -/
theorem getElem_moveaxisPerm {n src dst : Nat} (hs : src < n) (hd : dst < n) (k : Nat)
    (hk : k < (moveaxisPerm n src dst).length) :
    (moveaxisPerm n src dst)[k] =
      if k < dst then (if k < src then k else k + 1)
      else if k = dst then src else (if k - 1 < src then k - 1 else k) := by
  have hk' : k < n := by rwa [length_moveaxisPerm hs hd] at hk
  unfold moveaxisPerm
  simp only [erase_range_eq_eraseIdx hs, List.getElem_insertIdx, List.getElem_eraseIdx,
    List.getElem_range]
  split
  · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · congr 1; lia

/-- `moveaxisPerm n src dst` is a permutation of the `n` axes when `src` and `dst` are axes. -/
theorem isPermutation_moveaxisPerm {n src dst : Nat} (hs : src < n) (hd : dst < n) :
    IsPermutation (moveaxisPerm n src dst) n := by
  unfold IsPermutation moveaxisPerm
  refine (List.perm_insertIdx _ _ ?_).trans (List.perm_cons_erase (List.mem_range.2 hs)).symm
  simp only [List.length_erase, List.mem_range, hs, ↓reduceIte, List.length_range]
  lia

/-- `moveaxisPerm n src dst` is a permutation of the `n` axes exactly when `src` and `dst` are axes,
or when neither is (`n ≤ src` and `n < dst`), in which case it is the identity. -/
theorem isPermutation_moveaxisPerm_iff {n src dst : Nat} :
    IsPermutation (moveaxisPerm n src dst) n ↔ (src < n ∧ dst < n) ∨ (n ≤ src ∧ n < dst) := by
  constructor
  · intro h
    have hl := h.length_eq
    simp only [moveaxisPerm, List.length_insertIdx, List.length_erase, List.mem_range,
      List.length_range] at hl
    split at hl <;> split at hl <;> lia
  · rintro (⟨hs, hd⟩ | ⟨hs, hd⟩)
    · exact isPermutation_moveaxisPerm hs hd
    · unfold moveaxisPerm
      rw [List.erase_of_not_mem (by simp; lia), List.insertIdx_of_length_lt (by simp; lia)]
      exact List.Perm.refl _

/-- The shape of `moveaxis`: axis `src` of `s` moved to position `dst`. -/
theorem permuteShape_moveaxisPerm {s : Shape} {src dst : Nat} (hs : src < s.length)
    (hd : dst < s.length) :
    permuteShape s (moveaxisPerm s.length src dst) = (s.eraseIdx src).insertIdx dst s[src] := by
  apply List.ext_getElem
  · rw [length_permuteShape, length_moveaxisPerm hs hd, List.length_insertIdx,
      List.length_eraseIdx_of_lt hs]
    split <;> lia
  · intro k h₁ h₂
    rw [getElem_permuteShape, getElem_moveaxisPerm hs hd]
    simp only [List.getElem_insertIdx, List.getElem_eraseIdx]
    have hk : k < s.length := by simpa [length_moveaxisPerm hs hd] using h₁
    by_cases h1 : k < dst
    · by_cases h2 : k < src
      · simp [h1, h2, List.getElem?_eq_getElem hk]
      · simp [h1, h2, List.getElem?_eq_getElem (show k + 1 < s.length by lia)]
    · by_cases h3 : k = dst
      · subst h3; simp [List.getElem?_eq_getElem hs]
      · by_cases h4 : k - 1 < src
        · simp [h1, h3, h4, List.getElem?_eq_getElem (show k - 1 < s.length by lia)]
        · simp only [h1, h3, h4, ↓reduceIte, ↓reduceDIte, getD_eq_getElem_of_lt hk]
          congr 1; lia

/-- The source multi-index of `moveaxis`: the coordinate `dst` of `j` moved back to position
`src`. -/
theorem permuteSource_moveaxisPerm {n src dst : Nat} (hs : src < n) (hd : dst < n) {j : List Nat}
    (hj : j.length = n) :
    permuteSource (moveaxisPerm n src dst) n j = (j.eraseIdx dst).insertIdx src (j[dst]'(by lia)) := by
  have hl : ((j.eraseIdx dst).insertIdx src (j[dst]'(by lia))).length = n := by
    rw [List.length_insertIdx, List.length_eraseIdx_of_lt (by lia)]
    split <;> lia
  refine permuteSource_eq_of (isPermutation_moveaxisPerm hs hd) hj hl fun k hk => ?_
  have hk' : k < n := by rwa [length_moveaxisPerm hs hd] at hk
  simp only [getElem_moveaxisPerm hs hd, List.getElem_insertIdx, List.getElem_eraseIdx]
  by_cases h1 : k < dst
  · by_cases h2 : k < src
    · simp [h1, h2]
    · simp [h1, h2, show ¬ k + 1 < src by lia, show k + 1 ≠ src by lia]
  · by_cases h3 : k = dst
    · subst h3; simp
    · by_cases h4 : k - 1 < src
      · simp only [h1, h3, h4, ↓reduceIte, ↓reduceDIte, show ¬ k - 1 < dst by lia]
        congr 1; lia
      · simp only [h1, h3, h4, ↓reduceIte, ↓reduceDIte, show ¬ k < src by lia,
          show k ≠ src by lia, show ¬ k - 1 < dst by lia]
        congr 1; lia

/-- `moveaxis?` on two axes is `permuteDims` with `moveaxisPerm`. -/
theorem moveaxis?_eq {a : NDArray α} {src dst : Nat} (hs : src < a.ndim) (hd : dst < a.ndim) :
    a.moveaxis? src dst =
      some (a.permuteDims (moveaxisPerm a.ndim src dst) (isPermutation_moveaxisPerm hs hd)) :=
  permuteDims?_eq _

/-- `moveaxis?` succeeds when `src` and `dst` are axes of `a`. It also succeeds, returning `a`, when
neither is (`a.ndim ≤ src` and `a.ndim < dst`), and fails otherwise. -/
theorem isSome_moveaxis? (a : NDArray α) (src dst : Nat) :
    (a.moveaxis? src dst).isSome ↔ (src < a.ndim ∧ dst < a.ndim) ∨ (a.ndim ≤ src ∧ a.ndim < dst) := by
  rw [moveaxis?, isSome_permuteDims?, isPermutation_moveaxisPerm_iff]

/-- When `moveaxis? src dst` succeeds on an axis `src`, `dst` is an axis. -/
theorem lt_of_moveaxis?_eq_some {a b : NDArray α} {src dst : Nat} (h : a.moveaxis? src dst = some b)
    (hs : src < a.ndim) : dst < a.ndim := by
  have := (isSome_moveaxis? a src dst).1 (by rw [h]; rfl)
  lia

/-- The shape of `moveaxis? src dst`: axis `src` of `a` moved to position `dst`, the other axes in
order. -/
theorem shape_of_moveaxis?_eq_some {a b : NDArray α} {src dst : Nat}
    (h : a.moveaxis? src dst = some b) (hs : src < a.ndim) :
    b.shape = (a.shape.eraseIdx src).insertIdx dst (a.shape[src]'hs) := by
  have hd := lt_of_moveaxis?_eq_some h hs
  rw [moveaxis?_eq hs hd, Option.some.injEq] at h
  subst h
  rw [shape_permuteDims]
  exact permuteShape_moveaxisPerm hs hd

/-- The entry of the result of `moveaxis? src dst` at `j` is the entry of `a` at `j` with its
coordinate `dst` moved back to position `src`. -/
theorem getElem_of_moveaxis?_eq_some {a b : NDArray α} {src dst : Nat}
    (h : a.moveaxis? src dst = some b) (hs : src < a.ndim) (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = a[(j.eraseIdx dst).insertIdx src (j[dst]'(by
        rw [hj.length_eq, shape_of_moveaxis?_eq_some h hs, List.length_insertIdx,
          List.length_eraseIdx_of_lt hs]
        have := lt_of_moveaxis?_eq_some h hs
        simp only [ndim] at this hs
        split <;> lia))]'(by
        have hd := lt_of_moveaxis?_eq_some h hs
        rw [moveaxis?_eq hs hd, Option.some.injEq] at h
        subst h
        have := inBounds_permuteSource (s := a.shape)
          (isPermutation_moveaxisPerm (n := a.shape.length) hs hd) (by simpa [ndim] using hj)
        rwa [permuteSource_moveaxisPerm (n := a.shape.length) hs hd
          (by rw [hj.length_eq]; simp [length_moveaxisPerm hs hd]; rfl)] at this) := by
  have hd := lt_of_moveaxis?_eq_some h hs
  rw [moveaxis?_eq hs hd, Option.some.injEq] at h
  subst h
  rw [getElem_permuteDims]
  exact getElem_congr (permuteSource_moveaxisPerm hs hd
    (by rw [hj.length_eq]; simp [length_moveaxisPerm hs hd])) _

@[simp] theorem shape_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) :
    (a.expandDims k hk).shape = a.shape.insertIdx k 1 := by rfl

/-- Removing a coordinate `0` along an axis of length `1` keeps the row-major position. -/
theorem flatIndex_eraseIdx {s : Shape} {k : Nat} (hk : k ≤ s.length) {j : List Nat}
    (hj : InBounds j (s.insertIdx k 1)) : flatIndex s (j.eraseIdx k) = flatIndex (s.insertIdx k 1) j := by
  rw [insertIdx_eq_take_cons_drop hk] at hj ⊢
  have hl : (j.take k).length = (s.take k).length := by
    have := hj.length_eq
    simp at this ⊢
    lia
  have hjk : k < j.length := by
    have := hj.length_eq
    simp at this
    lia
  have hsplit : j = j.take k ++ j[k] :: j.drop (k + 1) := (take_append_getElem_cons_drop j hjk).symm
  have hj' := hj
  rw [hsplit] at hj'
  have h0 : j[k] = 0 := by have := (hj'.append_right hl).1; lia
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [hsplit]
  conv => lhs; rw [← List.take_append_drop k s]
  rw [flatIndex_append hl, flatIndex_append hl, flatIndex_cons_cons, h0, size_cons]
  simp

@[simp] theorem getElem_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.expandDims k hk).shape) :
    (a.expandDims k hk)[j] = a[j.eraseIdx k]'(inBounds_eraseIdx hk (by simpa using hj)) := by
  have hj' : InBounds j (a.shape.insertIdx k 1) := hj
  rw [getElem_of_eq (show a.expandDims k hk = a.reshape (a.shape.insertIdx k 1)
    (size_insertIdx_one hk) from rfl), getElem_reshape]
  refine getElem_congr ?_ _
  rw [← flatIndex_eraseIdx hk hj', unflattenIndex_flatIndex (inBounds_eraseIdx hk hj')]

/-! ### `flatten` and `expandDims?` -/

/-- `flatten` has one axis, of length the number of entries of `a`. -/
theorem shape_flatten (a : NDArray α) : a.flatten.shape = [a.shape.size] := by rfl

/-- The coordinate of a valid multi-index of a 1-dimensional shape is below its length. -/
theorem headD_lt_of_inBounds_singleton {j : List Nat} {n : Nat} (h : InBounds j [n]) :
    j.headD 0 < n := by
  match j, h with
  | [i], h => exact h.1

/-- The entry of `flatten` at position `i` is the entry of `a` at row-major position `i`. -/
@[simp] theorem getElem_flatten (a : NDArray α) (j : List Nat) (hj : InBounds j a.flatten.shape) :
    a.flatten[j] = a[unflattenIndex a.shape (j.headD 0)]'(inBounds_unflattenIndex
      (headD_lt_of_inBounds_singleton (by simpa [shape_flatten] using hj))) := by
  rw [getElem_of_eq (show a.flatten = a.reshape [a.shape.size] (by simp) from rfl), getElem_reshape]
  match j, hj with
  | [i], _ => simp

/-- `expandDims? k` with `k ≤ a.ndim` is `expandDims`. -/
theorem expandDims?_eq {a : NDArray α} {k : Nat} (hk : k ≤ a.ndim) :
    a.expandDims? k = some (a.expandDims k hk) := by
  simp [expandDims?, hk]

/-- `expandDims? k` fails for `k > a.ndim`. -/
theorem expandDims?_eq_none {a : NDArray α} {k : Nat} (hk : a.ndim < k) : a.expandDims? k = none := by
  simp [expandDims?, show ¬ k ≤ a.ndim by lia]

/-- `expandDims?` succeeds exactly on the positions `k ≤ a.ndim`. -/
theorem isSome_expandDims? (a : NDArray α) (k : Nat) : (a.expandDims? k).isSome ↔ k ≤ a.ndim := by
  by_cases hk : k ≤ a.ndim
  · simp [expandDims?_eq hk, hk]
  · simp [expandDims?_eq_none (show a.ndim < k by lia), hk]

/-- The result of `expandDims? k` has an axis of length `1` inserted at position `k`. -/
theorem shape_of_expandDims?_eq_some {a b : NDArray α} {k : Nat} (h : a.expandDims? k = some b) :
    b.shape = a.shape.insertIdx k 1 := by
  unfold expandDims? at h
  split at h
  · cases h; rfl
  · cases h

/-- The entry of the result of `expandDims? k` at `j` is the entry of `a` at `j` without its
coordinate `k`. -/
theorem getElem_of_expandDims?_eq_some {a b : NDArray α} {k : Nat} (h : a.expandDims? k = some b)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = a[j.eraseIdx k]'(by
      unfold expandDims? at h
      split at h
      · rename_i hk; cases h; exact inBounds_eraseIdx hk hj
      · cases h) := by
  unfold expandDims? at h
  split at h
  · rename_i hk; cases h; exact getElem_expandDims ..
  · cases h

end NDArray

end Numeric
