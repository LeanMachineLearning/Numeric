/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Statistics
import all Numeric.NDArray.Statistics
public import Numeric.Spec.NDArray.Reduce
public import Numeric.Spec.NDArray.Elementwise
public import Numeric.Spec.FloatOrder
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Elementwise
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Statistics`

The theorems about the definitions of `Numeric.NDArray.Statistics`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Statistics`.

The theorems on the order of the results assume `LawfulNaNOrder α` (`Numeric.Spec.FloatOrder`): the
order laws of IEEE 754, where a NaN is an element `x` with `(x == x) = false` (for floats, exactly
the `x` with `x.isNaN`, by `Float.beq_self_eq_not_isNaN`). The integer types, `Bool`, `Float` and
`Float32` satisfy them, and so do `Complex Float` and `Complex Float32` with NumPy's lexicographic
order, a complex number being NaN when a part is (`LawfulNaNOrder.complex`).

## Maximum and minimum

* `isSome_max?`: `max?` succeeds exactly when the axes are valid and the fibers are not empty;
  `shape_max?` gives the shape of the result.
* `getElem_max?`: the entry at `j` folds the fiber of `j` with `Scalar.maximum`, in row-major order.
* `getElem_max?_mem`, `le_getElem_max?`: it is an entry of the fiber, `≥` all its entries when the
  fiber has no NaN.
* `getElem_max?_nan`: it is NaN when the fiber has a NaN, as in NumPy.
* `max?_none`: without an axis, the fold of all the entries.
* The same for `min?`: `getElem_min?`, `getElem_min?_mem`, `getElem_min?_le`, `getElem_min?_nan`,
  `min?_none`.

## Position of the maximum and of the minimum

* `argBestList_spec`, `argBestList_eq_iff`: for a strict weak order `better`, `argBestList better l`
  is the first position of a best element of `l`.
* `isFirstMax_argBestList_argmaxBetter`, `isFirstNaN_argBestList_argmaxBetter`: NumPy's `argmax` of
  a list is the first position of a maximum (`IsFirstMax`), or of the first NaN (`IsFirstNaN`) if
  there is one. The same for `argmin` (`IsFirstMin`).
* `isSome_argmax?`, `shape_argmax?`, `getElem_argmax?`: `argmax?` succeeds exactly when the axis is
  valid and the fibers are not empty, and its entry at `j` is the position of `argmax` in the fiber
  of `j`.
* `isFirstMax_getElem_argmax?`, `isFirstNaN_getElem_argmax?`: so this entry is the first position of
  a maximum of the fiber, or of its first NaN.
* `argmax?_none`: without an axis, the position in the list of all the entries.
* The same for `argmin?`.

## Mean, variance, standard deviation and cumulative operations

These are specified as folds in a fixed order, which matters for floating-point numbers:
`getElem_mean` (`meanAll` of the fiber, in NumPy's order), `getElem_var` (`varAll`), `getElem_std`,
`getElem_cumulative` (the fold of the prefix of the line through `j`), `getElem_cumulativeSum`,
`getElem_cumulativeProd`, and `cumulative?_eq`, `isSome_cumulative?` for the `?` versions;
`cumulative?_eq_atLeast1d` with `getElem_atLeast1d_of_ndim_eq_zero` cover 0-dimensional arrays,
which NumPy's accumulations treat as 1-dimensional.
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### Folds of lists -/

section Lists

variable {α : Type u}

theorem getElem_scanFirst (f : α → α → α) (init : α) (l : List α) (i : Nat)
    (h : i < (scanFirst f init l).length) :
    (scanFirst f init l)[i] = foldFirstList f init (l.take i) := by
  cases l with
  | nil =>
    have hi : i = 0 := by simp [scanFirst] at h; lia
    subst hi
    rfl
  | cons x xs =>
    cases i with
    | zero => rfl
    | succ i => simp [scanFirst, foldFirstList, List.getElem_scanl]

theorem argBestStep_foldl (better : α → α → Bool) (ys : List α) (p : Nat) (b : α) (n : Nat)
    (h : p < n) :
    (ys.foldl (argBestStep better) (p, b, n)).1 < n + ys.length ∧
      (ys.foldl (argBestStep better) (p, b, n)).2.2 = n + ys.length := by
  induction ys generalizing p b n with
  | nil => simpa using h
  | cons y ys ih =>
    have step : argBestStep better (p, b, n) y =
        if better y b then (n, y, n + 1) else (p, b, n + 1) := by rfl
    simp only [List.foldl_cons, List.length_cons, step]
    split
    · have := ih n y (n + 1) (by lia)
      exact ⟨by lia, by lia⟩
    · have := ih p b (n + 1) (by lia)
      exact ⟨by lia, by lia⟩

/-- The position returned by `argBestList` is a position of the list, if it is not empty. -/
theorem argBestList_lt (better : α → α → Bool) {l : List α} (hl : l ≠ []) :
    argBestList better l < l.length := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    have := (argBestStep_foldl better xs 0 x 1 (by lia)).1
    simp only [argBestList, List.length_cons]
    lia

/-- The invariant of `argBestList better` after the elements of `l`: the state is the position `p`
of a best element of `l`, this element, and the length of `l`; no element of `l` is better than
`l[p]`, which is better than the elements before it. -/
@[expose] def ArgBestInv (better : α → α → Bool) (l : List α) (s : Nat × α × Nat) : Prop :=
  s.2.2 = l.length ∧ ∃ hp : s.1 < l.length, s.2.1 = l[s.1] ∧
    (∀ i (hi : i < l.length), better l[i] l[s.1] = false) ∧
    ∀ i (hi : i < s.1), better l[s.1] l[i] = true

/-- For a strict weak order `better`, a step of `argBestList` keeps its invariant. -/
theorem argBestInv_step (better : α → α → Bool)
    (asymm : ∀ x y, better x y = true → better y x = false)
    (cotrans : ∀ x y z, better x y = true → better x z = true ∨ better z y = true)
    {l : List α} {s : Nat × α × Nat} (h : ArgBestInv better l s) (y : α) :
    ArgBestInv better (l ++ [y]) (argBestStep better s y) := by
  obtain ⟨p, b, n⟩ := s
  obtain ⟨hn, hp, hb, hmax, hfirst⟩ := h
  simp only at hn hp hb hmax hfirst
  subst hn hb
  have step : argBestStep better (p, l[p], l.length) y =
      if better y l[p] then (l.length, y, l.length + 1) else (p, l[p], l.length + 1) := by
    rfl
  have get_lt : ∀ i (hi : i < l.length), (l ++ [y])[i]'(by simp; lia) = l[i] := fun i hi =>
    List.getElem_append_left hi
  have get_eq : (l ++ [y])[l.length]'(by simp) = y := List.getElem_concat_length rfl _
  rw [step]
  split
  · rename_i hy
    refine ⟨by simp, by simp, get_eq.symm, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [get_eq]
      rcases Nat.lt_or_ge i l.length with hil | hil
      · rw [get_lt i hil]
        cases hc : better l[i] y
        · rfl
        · rcases cotrans _ _ l[p] hc with h' | h'
          · rw [hmax i hil] at h'; cases h'
          · rw [asymm _ _ hy] at h'; cases h'
      · have : i = l.length := by simp at hi; lia
        subst this
        rw [get_eq]
        cases hc : better y y
        · rfl
        · have := asymm _ _ hc; rw [hc] at this; cases this
    · simp only [get_eq, get_lt i hi]
      rcases cotrans _ _ l[i] hy with h' | h'
      · exact h'
      · rw [hmax i hi] at h'; cases h'
  · rename_i hy
    refine ⟨by simp, by simp; lia, (get_lt p hp).symm, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [get_lt p hp]
      rcases Nat.lt_or_ge i l.length with hil | hil
      · rw [get_lt i hil]; exact hmax i hil
      · have : i = l.length := by simp at hi; lia
        subst this
        rw [get_eq]
        simpa using hy
    · simp only [get_lt p hp, get_lt i (Nat.lt_trans hi hp)]
      exact hfirst i hi

/-- For a strict weak order `better`, the steps of `argBestList` over `ys` keep its invariant. -/
theorem argBestInv_foldl_append (better : α → α → Bool)
    (asymm : ∀ x y, better x y = true → better y x = false)
    (cotrans : ∀ x y z, better x y = true → better x z = true ∨ better z y = true)
    (ys : List α) {l : List α} {s : Nat × α × Nat} (h : ArgBestInv better l s) :
    ArgBestInv better (l ++ ys) (ys.foldl (argBestStep better) s) := by
  induction ys generalizing l s with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.foldl_cons, List.append_cons]
    exact ih (argBestInv_step better asymm cotrans h y)

/-- For a strict weak order `better`, the invariant holds after the whole list. -/
theorem argBestInv_foldl (better : α → α → Bool)
    (asymm : ∀ x y, better x y = true → better y x = false)
    (cotrans : ∀ x y z, better x y = true → better x z = true ∨ better z y = true)
    (x : α) (xs : List α) :
    ArgBestInv better (x :: xs) (xs.foldl (argBestStep better) (0, x, 1)) := by
  refine argBestInv_foldl_append better asymm cotrans xs (l := [x]) ?_
  refine ⟨rfl, by simp, rfl, fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have : i = 0 := by simp at hi; lia
  subst this
  show better x x = false
  cases hc : better x x
  · rfl
  · have := asymm _ _ hc; rw [hc] at this; cases this

/-- For a strict weak order `better` (asymmetric, and `better x y` implies `better x z` or
`better z y`), `argBestList better l` is the first position of a best element of the nonempty list
`l`: no element of `l` is better than the element at that position, which is better than every
element before it. -/
theorem argBestList_spec (better : α → α → Bool)
    (asymm : ∀ x y, better x y = true → better y x = false)
    (cotrans : ∀ x y z, better x y = true → better x z = true ∨ better z y = true)
    {l : List α} (hl : l ≠ []) :
    (∀ i (hi : i < l.length), better l[i] (l[argBestList better l]'(argBestList_lt better hl)) =
      false) ∧
    ∀ i (hi : i < argBestList better l),
      better (l[argBestList better l]'(argBestList_lt better hl))
        (l[i]'(Nat.lt_trans hi (argBestList_lt better hl))) = true := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨_, _, _, hmax, hfirst⟩ := argBestInv_foldl better asymm cotrans x xs
    exact ⟨hmax, hfirst⟩

/-- For a strict weak order `better`, `argBestList better l` is the only position `p` of the nonempty
list `l` such that no element of `l` is better than `l[p]`, and `l[p]` is better than the elements
before it. -/
theorem argBestList_eq_iff (better : α → α → Bool)
    (asymm : ∀ x y, better x y = true → better y x = false)
    (cotrans : ∀ x y z, better x y = true → better x z = true ∨ better z y = true)
    {l : List α} (hl : l ≠ []) (p : Nat) :
    argBestList better l = p ↔ ∃ hp : p < l.length,
      (∀ i (hi : i < l.length), better l[i] l[p] = false) ∧
      ∀ i (hi : i < p), better l[p] l[i] = true := by
  constructor
  · rintro rfl
    exact ⟨argBestList_lt better hl, argBestList_spec better asymm cotrans hl⟩
  · rintro ⟨hp, hmax, hfirst⟩
    obtain ⟨hmax', hfirst'⟩ := argBestList_spec better asymm cotrans hl
    have hq := argBestList_lt better hl
    rcases Nat.lt_trichotomy (argBestList better l) p with h | h | h
    · have := hfirst _ h
      rw [hmax' p hp] at this
      cases this
    · exact h
    · have := hfirst' p h
      rw [hmax _ hq] at this
      cases this

/-- `p` is the position of the first NaN of `l`: `l[p]` is a NaN (an element `x` with
`(x == x) = false`), and no element before it is. -/
@[expose] def IsFirstNaN [BEq α] (l : List α) (p : Nat) : Prop :=
  ∃ hp : p < l.length, (l[p] == l[p]) = false ∧
    ∀ i (hi : i < p), (l[i]'(Nat.lt_trans hi hp) == l[i]'(Nat.lt_trans hi hp)) = true

/-- `p` is the first position of a maximum of `l`: every element of `l` is `≤ l[p]`, and the elements
before position `p` are `< l[p]`. -/
@[expose] def IsFirstMax [LE α] [LT α] (l : List α) (p : Nat) : Prop :=
  ∃ hp : p < l.length, (∀ x ∈ l, x ≤ l[p]) ∧ ∀ i (hi : i < p), l[i]'(Nat.lt_trans hi hp) < l[p]

/-- `p` is the first position of a minimum of `l`: `l[p]` is `≤` every element of `l`, and `<` the
elements before position `p`. -/
@[expose] def IsFirstMin [LE α] [LT α] (l : List α) (p : Nat) : Prop :=
  ∃ hp : p < l.length, (∀ x ∈ l, l[p] ≤ x) ∧ ∀ i (hi : i < p), l[p] < l[i]'(Nat.lt_trans hi hp)

end Lists

namespace Scalar

variable {α : Type u} [LT α] [DecidableLT α] [BEq α]

/-- `y` replaces `b` in `argmax` when `b < y`, or when `y` is NaN and `b` is not. -/
theorem argmaxBetter_eq_true_iff (y b : α) :
    argmaxBetter y b = true ↔ b < y ∨ ((y == y) = false ∧ (b == b) = true) := by
  simp [argmaxBetter]

/-- `y` replaces `b` in `argmin` when `y < b`, or when `y` is NaN and `b` is not. -/
theorem argminBetter_eq_true_iff (y b : α) :
    argminBetter y b = true ↔ y < b ∨ ((y == y) = false ∧ (b == b) = true) := by
  simp [argminBetter]

variable [LE α] [LawfulNaNOrder α]

/-- `argmaxBetter` is asymmetric. -/
theorem argmaxBetter_asymm (x y : α) (h : argmaxBetter x y = true) : argmaxBetter y x = false := by
  rw [argmaxBetter_eq_true_iff] at h
  cases hc : argmaxBetter y x
  · rfl
  · rw [argmaxBetter_eq_true_iff] at hc
    rcases h with h | ⟨hx, hy⟩ <;> rcases hc with hc | ⟨hy', hx'⟩
    · exact absurd hc (LawfulNaNOrder.lt_asymm h)
    · rw [LawfulNaNOrder.beq_self_of_lt_left h] at hy'; cases hy'
    · exact absurd hc (LawfulNaNOrder.not_lt_of_nan_left hx)
    · rw [hy] at hy'; cases hy'

/-- If `x` is better than `y` for `argmax`, every `z` is worse than `x` or better than `y`. -/
theorem argmaxBetter_cotrans (x y z : α) (h : argmaxBetter x y = true) :
    argmaxBetter x z = true ∨ argmaxBetter z y = true := by
  simp only [argmaxBetter_eq_true_iff] at h ⊢
  cases hz : z == z
  · rcases h with h | ⟨_, hy⟩
    · exact .inr (.inr ⟨rfl, LawfulNaNOrder.beq_self_of_lt_left h⟩)
    · exact .inr (.inr ⟨rfl, hy⟩)
  · rcases h with h | ⟨hx, _⟩
    · exact (LawfulNaNOrder.lt_or_lt h hz).symm.imp .inl .inl
    · exact .inl (.inr ⟨hx, rfl⟩)

/-- `argminBetter` is asymmetric. -/
theorem argminBetter_asymm (x y : α) (h : argminBetter x y = true) : argminBetter y x = false := by
  rw [argminBetter_eq_true_iff] at h
  cases hc : argminBetter y x
  · rfl
  · rw [argminBetter_eq_true_iff] at hc
    rcases h with h | ⟨hx, hy⟩ <;> rcases hc with hc | ⟨hy', hx'⟩
    · exact absurd hc (LawfulNaNOrder.lt_asymm h)
    · rw [LawfulNaNOrder.beq_self_of_lt_right h] at hy'; cases hy'
    · exact absurd hc (LawfulNaNOrder.not_lt_of_nan_right hx)
    · rw [hy] at hy'; cases hy'

/-- If `x` is better than `y` for `argmin`, every `z` is worse than `x` or better than `y`. -/
theorem argminBetter_cotrans (x y z : α) (h : argminBetter x y = true) :
    argminBetter x z = true ∨ argminBetter z y = true := by
  simp only [argminBetter_eq_true_iff] at h ⊢
  cases hz : z == z
  · rcases h with h | ⟨_, hy⟩
    · exact .inr (.inr ⟨rfl, LawfulNaNOrder.beq_self_of_lt_right h⟩)
    · exact .inr (.inr ⟨rfl, hy⟩)
  · rcases h with h | ⟨hx, _⟩
    · exact (LawfulNaNOrder.lt_or_lt h hz).imp .inl .inl
    · exact .inl (.inr ⟨hx, rfl⟩)

end Scalar

section Lists

variable {α : Type u} [LT α] [DecidableLT α] [BEq α] [LE α] [LawfulNaNOrder α]

/-- NumPy's `argmax` of a list with a NaN is the position of its first NaN. -/
theorem isFirstNaN_argBestList_argmaxBetter {l : List α} (h : ∃ x ∈ l, (x == x) = false) :
    IsFirstNaN l (argBestList Scalar.argmaxBetter l) := by
  have hl : l ≠ [] := by rintro rfl; simp at h
  obtain ⟨hmax, hfirst⟩ := argBestList_spec _ Scalar.argmaxBetter_asymm
    Scalar.argmaxBetter_cotrans hl
  obtain ⟨x, hx, hxn⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hp := argBestList_lt Scalar.argmaxBetter hl
  have hpn : (l[argBestList Scalar.argmaxBetter l] == l[argBestList Scalar.argmaxBetter l]) =
      false := by
    have := hmax k hk
    cases hc : (l[argBestList Scalar.argmaxBetter l] == l[argBestList Scalar.argmaxBetter l])
    · rfl
    · rw [← Bool.not_eq_true, Scalar.argmaxBetter_eq_true_iff] at this
      exact absurd (.inr ⟨hxn, hc⟩) this
  refine ⟨hp, hpn, fun i hi => ?_⟩
  have := hfirst i hi
  rw [Scalar.argmaxBetter_eq_true_iff] at this
  rcases this with h' | ⟨_, h'⟩
  · exact absurd h' (LawfulNaNOrder.not_lt_of_nan_right hpn)
  · exact h'

/-- NumPy's `argmax` of a nonempty list without NaN is the first position of a maximum. -/
theorem isFirstMax_argBestList_argmaxBetter {l : List α} (hl : l ≠ [])
    (h : ∀ x ∈ l, (x == x) = true) : IsFirstMax l (argBestList Scalar.argmaxBetter l) := by
  obtain ⟨hmax, hfirst⟩ := argBestList_spec _ Scalar.argmaxBetter_asymm
    Scalar.argmaxBetter_cotrans hl
  have hp := argBestList_lt Scalar.argmaxBetter hl
  have hpn := h _ (List.getElem_mem hp)
  refine ⟨hp, fun x hx => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := hmax k hk
    rw [← Bool.not_eq_true, Scalar.argmaxBetter_eq_true_iff] at this
    exact (LawfulNaNOrder.not_lt_iff_le hpn (h _ hx)).1 fun h' => this (.inl h')
  · have := hfirst i hi
    rw [Scalar.argmaxBetter_eq_true_iff] at this
    rcases this with h' | ⟨h', _⟩
    · exact h'
    · rw [hpn] at h'; cases h'

/-- NumPy's `argmin` of a list with a NaN is the position of its first NaN. -/
theorem isFirstNaN_argBestList_argminBetter {l : List α} (h : ∃ x ∈ l, (x == x) = false) :
    IsFirstNaN l (argBestList Scalar.argminBetter l) := by
  have hl : l ≠ [] := by rintro rfl; simp at h
  obtain ⟨hmax, hfirst⟩ := argBestList_spec _ Scalar.argminBetter_asymm
    Scalar.argminBetter_cotrans hl
  obtain ⟨x, hx, hxn⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hp := argBestList_lt Scalar.argminBetter hl
  have hpn : (l[argBestList Scalar.argminBetter l] == l[argBestList Scalar.argminBetter l]) =
      false := by
    have := hmax k hk
    cases hc : (l[argBestList Scalar.argminBetter l] == l[argBestList Scalar.argminBetter l])
    · rfl
    · rw [← Bool.not_eq_true, Scalar.argminBetter_eq_true_iff] at this
      exact absurd (.inr ⟨hxn, hc⟩) this
  refine ⟨hp, hpn, fun i hi => ?_⟩
  have := hfirst i hi
  rw [Scalar.argminBetter_eq_true_iff] at this
  rcases this with h' | ⟨_, h'⟩
  · exact absurd h' (LawfulNaNOrder.not_lt_of_nan_left hpn)
  · exact h'

/-- NumPy's `argmin` of a nonempty list without NaN is the first position of a minimum. -/
theorem isFirstMin_argBestList_argminBetter {l : List α} (hl : l ≠ [])
    (h : ∀ x ∈ l, (x == x) = true) : IsFirstMin l (argBestList Scalar.argminBetter l) := by
  obtain ⟨hmax, hfirst⟩ := argBestList_spec _ Scalar.argminBetter_asymm
    Scalar.argminBetter_cotrans hl
  have hp := argBestList_lt Scalar.argminBetter hl
  have hpn := h _ (List.getElem_mem hp)
  refine ⟨hp, fun x hx => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := hmax k hk
    rw [← Bool.not_eq_true, Scalar.argminBetter_eq_true_iff] at this
    exact (LawfulNaNOrder.not_lt_iff_le (h _ hx) hpn).1 fun h' => this (.inl h')
  · have := hfirst i hi
    rw [Scalar.argminBetter_eq_true_iff] at this
    rcases this with h' | ⟨h', _⟩
    · exact h'
    · rw [hpn] at h'; cases h'

end Lists

section Lists

variable {α : Type u}

/-- `foldFirstList f init l` is an element of the nonempty list `l` when `f` returns one of its
arguments. -/
theorem foldFirstList_mem (f : α → α → α) (hf : ∀ a b, f a b = a ∨ f a b = b) (init : α)
    {l : List α} (hl : l ≠ []) : foldFirstList f init l ∈ l := by
  cases l with
  | nil => contradiction
  | cons x xs => exact List.foldl_mem_cons_of_eq_or_eq f hf x xs

end Lists

namespace Scalar

variable {α : Type u} [LT α] [DecidableLT α] [BEq α]

/-- NumPy's `maximum` returns one of its arguments. -/
theorem maximum_eq_or (a b : α) : maximum a b = a ∨ maximum a b = b := by
  unfold maximum; split <;> simp

/-- NumPy's `minimum` returns one of its arguments. -/
theorem minimum_eq_or (a b : α) : minimum a b = a ∨ minimum a b = b := by
  unfold minimum; split <;> simp

variable [LE α] [LawfulNaNOrder α]

/-- NumPy's `maximum` of two elements, one of which is NaN, is NaN. -/
theorem maximum_nan {a b : α} (h : (a == a) = false ∨ (b == b) = false) :
    (maximum a b == maximum a b) = false := by
  unfold maximum
  cases ha : a == a
  · simp [ha]
  · have hb : (b == b) = false := by simpa [ha] using h
    simp [LawfulNaNOrder.not_lt_of_nan_left hb, hb]

/-- NumPy's `minimum` of two elements, one of which is NaN, is NaN. -/
theorem minimum_nan {a b : α} (h : (a == a) = false ∨ (b == b) = false) :
    (minimum a b == minimum a b) = false := by
  unfold minimum
  cases ha : a == a
  · simp [ha]
  · have hb : (b == b) = false := by simpa [ha] using h
    simp [LawfulNaNOrder.not_lt_of_nan_right hb, hb]

/-- Without NaN, `a ≤ maximum a b`. -/
theorem le_maximum_left {a b : α} (ha : (a == a) = true) (hb : (b == b) = true) :
    a ≤ maximum a b := by
  unfold maximum
  by_cases h : b < a
  · simp [h, LawfulNaNOrder.le_refl ha]
  · simp [h, ha, (LawfulNaNOrder.not_lt_iff_le hb ha).1 h]

/-- Without NaN, `b ≤ maximum a b`. -/
theorem le_maximum_right {a b : α} (ha : (a == a) = true) (hb : (b == b) = true) :
    b ≤ maximum a b := by
  unfold maximum
  by_cases h : b < a
  · simp [h, LawfulNaNOrder.le_of_lt h]
  · simp [h, ha, LawfulNaNOrder.le_refl hb]

/-- Without NaN, `minimum a b ≤ a`. -/
theorem minimum_le_left {a b : α} (ha : (a == a) = true) (hb : (b == b) = true) :
    minimum a b ≤ a := by
  unfold minimum
  by_cases h : a < b
  · simp [h, LawfulNaNOrder.le_refl ha]
  · simp [h, ha, (LawfulNaNOrder.not_lt_iff_le ha hb).1 h]

/-- Without NaN, `minimum a b ≤ b`. -/
theorem minimum_le_right {a b : α} (ha : (a == a) = true) (hb : (b == b) = true) :
    minimum a b ≤ b := by
  unfold minimum
  by_cases h : a < b
  · simp [h, LawfulNaNOrder.le_of_lt h]
  · simp [h, ha, LawfulNaNOrder.le_refl hb]

end Scalar

section Lists

variable {α : Type u} [LT α] [DecidableLT α] [BEq α] [LE α] [LawfulNaNOrder α]

/-- The fold with `Scalar.maximum` of a list with a NaN is NaN. -/
theorem foldl_maximum_nan {x : α} {xs : List α} (h : ∃ z ∈ x :: xs, (z == z) = false) :
    (xs.foldl Scalar.maximum x == xs.foldl Scalar.maximum x) = false := by
  induction xs generalizing x with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at h
    obtain ⟨z, hz, hzn⟩ := h
    rcases hz with rfl | rfl | hz
    · exact ⟨_, List.mem_cons_self, Scalar.maximum_nan (.inl hzn)⟩
    · exact ⟨_, List.mem_cons_self, Scalar.maximum_nan (.inr hzn)⟩
    · exact ⟨z, List.mem_cons_of_mem _ hz, hzn⟩

/-- The fold with `Scalar.minimum` of a list with a NaN is NaN. -/
theorem foldl_minimum_nan {x : α} {xs : List α} (h : ∃ z ∈ x :: xs, (z == z) = false) :
    (xs.foldl Scalar.minimum x == xs.foldl Scalar.minimum x) = false := by
  induction xs generalizing x with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at h
    obtain ⟨z, hz, hzn⟩ := h
    rcases hz with rfl | rfl | hz
    · exact ⟨_, List.mem_cons_self, Scalar.minimum_nan (.inl hzn)⟩
    · exact ⟨_, List.mem_cons_self, Scalar.minimum_nan (.inr hzn)⟩
    · exact ⟨z, List.mem_cons_of_mem _ hz, hzn⟩

/-- The fold with `Scalar.maximum` of a list without NaN is `≥` its elements. -/
theorem le_foldl_maximum {x : α} {xs : List α} (h : ∀ z ∈ x :: xs, (z == z) = true) :
    ∀ z ∈ x :: xs, z ≤ xs.foldl Scalar.maximum x := by
  induction xs generalizing x with
  | nil => simpa using LawfulNaNOrder.le_refl (h x List.mem_cons_self)
  | cons y ys ih =>
    rw [List.foldl_cons]
    have hx := h x List.mem_cons_self
    have hy := h y (by simp)
    have hm : (Scalar.maximum x y == Scalar.maximum x y) = true := by
      rcases Scalar.maximum_eq_or x y with e | e <;> rw [e] <;> assumption
    have ih' := ih (x := Scalar.maximum x y) (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hm
      · exact h z (by simp [hz]))
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact LawfulNaNOrder.le_trans (Scalar.le_maximum_left hx hy) (ih' _ List.mem_cons_self)
    · exact LawfulNaNOrder.le_trans (Scalar.le_maximum_right hx hy) (ih' _ List.mem_cons_self)
    · exact ih' z (List.mem_cons_of_mem _ hz)

/-- The fold with `Scalar.minimum` of a list without NaN is `≤` its elements. -/
theorem foldl_minimum_le {x : α} {xs : List α} (h : ∀ z ∈ x :: xs, (z == z) = true) :
    ∀ z ∈ x :: xs, xs.foldl Scalar.minimum x ≤ z := by
  induction xs generalizing x with
  | nil => simpa using LawfulNaNOrder.le_refl (h x List.mem_cons_self)
  | cons y ys ih =>
    rw [List.foldl_cons]
    have hx := h x List.mem_cons_self
    have hy := h y (by simp)
    have hm : (Scalar.minimum x y == Scalar.minimum x y) = true := by
      rcases Scalar.minimum_eq_or x y with e | e <;> rw [e] <;> assumption
    have ih' := ih (x := Scalar.minimum x y) (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hm
      · exact h z (by simp [hz]))
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact LawfulNaNOrder.le_trans (ih' _ List.mem_cons_self) (Scalar.minimum_le_left hx hy)
    · exact LawfulNaNOrder.le_trans (ih' _ List.mem_cons_self) (Scalar.minimum_le_right hx hy)
    · exact ih' z (List.mem_cons_of_mem _ hz)

/-- NumPy's `max` of a list with a NaN is NaN: the fold with `Scalar.maximum` propagates NaNs. -/
theorem foldFirstList_maximum_nan (init : α) {l : List α} (h : ∃ x ∈ l, (x == x) = false) :
    (foldFirstList Scalar.maximum init l == foldFirstList Scalar.maximum init l) = false := by
  cases l with
  | nil => simp at h
  | cons x xs => exact foldl_maximum_nan h

/-- NumPy's `min` of a list with a NaN is NaN. -/
theorem foldFirstList_minimum_nan (init : α) {l : List α} (h : ∃ x ∈ l, (x == x) = false) :
    (foldFirstList Scalar.minimum init l == foldFirstList Scalar.minimum init l) = false := by
  cases l with
  | nil => simp at h
  | cons x xs => exact foldl_minimum_nan h

/-- NumPy's `max` of a list without NaN is `≥` every element of the list. -/
theorem le_foldFirstList_maximum (init : α) {l : List α} (h : ∀ x ∈ l, (x == x) = true) :
    ∀ x ∈ l, x ≤ foldFirstList Scalar.maximum init l := by
  cases l with
  | nil => simp
  | cons x xs => exact le_foldl_maximum h

/-- NumPy's `min` of a list without NaN is `≤` every element of the list. -/
theorem foldFirstList_minimum_le (init : α) {l : List α} (h : ∀ x ∈ l, (x == x) = true) :
    ∀ x ∈ l, foldFirstList Scalar.minimum init l ≤ x := by
  cases l with
  | nil => simp
  | cons x xs => exact foldl_minimum_le h

end Lists

/-! ### NumPy's order on complex numbers -/

/-- NumPy's order on complex numbers (`Complex.lt`, `Complex.le`: lexicographic, a NaN part making the
number NaN) satisfies the order laws when the order of the parts does, `ComplexPart.isNaN` detects
their NaNs, and `==` on the parts holds exactly for elements `≤` each other. -/
theorem LawfulNaNOrder.complex (α : Type) [ComplexFloat α] [LawfulNaNOrder α]
    (isNaN_eq : ∀ x : α, ComplexPart.isNaN x = !(x == x))
    (beq_iff : ∀ x y : α, (x == y) = true ↔ x ≤ y ∧ y ≤ x) : LawfulNaNOrder (Complex α) := by
  have hle : ∀ z w : Complex α, z ≤ w ↔ (z.re < w.re ∧ (z.im == z.im) = true ∧
      (w.im == w.im) = true) ∨ ((z.re == w.re) = true ∧ z.im ≤ w.im) := by
    intro z w
    show Complex.le z w = true ↔ _
    simp [Complex.le, isNaN_eq, Bool.and_assoc]
  have hlt : ∀ z w : Complex α, z < w ↔ (z.re < w.re ∧ (z.im == z.im) = true ∧
      (w.im == w.im) = true) ∨ ((z.re == w.re) = true ∧ z.im < w.im) := by
    intro z w
    show Complex.lt z w = true ↔ _
    simp [Complex.lt, isNaN_eq, Bool.and_assoc]
  have hok : ∀ z : Complex α, (z == z) = true ↔ (z.re == z.re) = true ∧ (z.im == z.im) = true := by
    intro z
    show (z.re == z.re && z.im == z.im) = true ↔ _
    simp
  -- From `z ≤ w` or `z < w`, both are not NaN.
  have ok_of_le : ∀ {z w : Complex α}, z ≤ w → (z == z) = true ∧ (w == w) = true := by
    intro z w h
    rw [hle] at h
    rw [hok, hok]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact ⟨⟨LawfulNaNOrder.beq_self_of_lt_left h1, h2⟩,
        ⟨LawfulNaNOrder.beq_self_of_lt_right h1, h3⟩⟩
    · have h1' := (beq_iff _ _).1 h1
      exact ⟨⟨LawfulNaNOrder.beq_self_of_le_left h1'.1, LawfulNaNOrder.beq_self_of_le_left h2⟩,
        ⟨LawfulNaNOrder.beq_self_of_le_right h1'.1, LawfulNaNOrder.beq_self_of_le_right h2⟩⟩
  have ok_of_lt : ∀ {z w : Complex α}, z < w → (z == z) = true ∧ (w == w) = true := by
    intro z w h
    rw [hlt] at h
    rw [hok, hok]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact ⟨⟨LawfulNaNOrder.beq_self_of_lt_left h1, h2⟩,
        ⟨LawfulNaNOrder.beq_self_of_lt_right h1, h3⟩⟩
    · have h1' := (beq_iff _ _).1 h1
      exact ⟨⟨LawfulNaNOrder.beq_self_of_le_left h1'.1, LawfulNaNOrder.beq_self_of_lt_left h2⟩,
        ⟨LawfulNaNOrder.beq_self_of_le_right h1'.1, LawfulNaNOrder.beq_self_of_lt_right h2⟩⟩
  refine ⟨fun {z w u} hzw hwu => ?_, fun {z w} hz hw => ?_, fun {z w} hz hw => ?_,
    fun {z w} hz h => ?_, fun {z w} hw h => ?_, fun {z w} hz h => ?_, fun {z w} hw h => ?_⟩
  · -- transitivity
    rw [hle] at hzw hwu ⊢
    rcases hzw with ⟨a1, a2, _⟩ | ⟨a1, a2⟩ <;> rcases hwu with ⟨b1, _, b3⟩ | ⟨b1, b2⟩
    · exact .inl ⟨LawfulNaNOrder.lt_trans a1 b1, a2, b3⟩
    · exact .inl ⟨LawfulNaNOrder.lt_of_lt_of_le a1 ((beq_iff _ _).1 b1).1, a2,
        LawfulNaNOrder.beq_self_of_le_right b2⟩
    · exact .inl ⟨LawfulNaNOrder.lt_of_le_of_lt ((beq_iff _ _).1 a1).1 b1,
        LawfulNaNOrder.beq_self_of_le_left a2, b3⟩
    · have a1' := (beq_iff _ _).1 a1
      have b1' := (beq_iff _ _).1 b1
      exact .inr ⟨(beq_iff _ _).2 ⟨LawfulNaNOrder.le_trans a1'.1 b1'.1,
        LawfulNaNOrder.le_trans b1'.2 a1'.2⟩, LawfulNaNOrder.le_trans a2 b2⟩
  · -- totality
    rw [hok] at hz hw
    rw [hle, hle]
    rcases LawfulNaNOrder.le_total hz.1 hw.1 with h1 | h1
    · by_cases h2 : w.re ≤ z.re
      · rcases LawfulNaNOrder.le_total hz.2 hw.2 with h3 | h3
        · exact .inl (.inr ⟨(beq_iff _ _).2 ⟨h1, h2⟩, h3⟩)
        · exact .inr (.inr ⟨(beq_iff _ _).2 ⟨h2, h1⟩, h3⟩)
      · exact .inl (.inl ⟨(LawfulNaNOrder.lt_iff_not_le hz.1 hw.1).2 h2, hz.2, hw.2⟩)
    · by_cases h2 : z.re ≤ w.re
      · rcases LawfulNaNOrder.le_total hz.2 hw.2 with h3 | h3
        · exact .inl (.inr ⟨(beq_iff _ _).2 ⟨h2, h1⟩, h3⟩)
        · exact .inr (.inr ⟨(beq_iff _ _).2 ⟨h1, h2⟩, h3⟩)
      · exact .inr (.inl ⟨(LawfulNaNOrder.lt_iff_not_le hw.1 hz.1).2 h2, hw.2, hz.2⟩)
  · -- `<` is the negation of the reverse `≤`
    rw [hok] at hz hw
    rw [hlt, hle]
    constructor
    · rintro (⟨h1, -, -⟩ | ⟨h1, h2⟩) (⟨h3, -, -⟩ | ⟨h3, h4⟩)
      · exact LawfulNaNOrder.lt_asymm h1 h3
      · exact LawfulNaNOrder.not_le_of_lt h1 ((beq_iff _ _).1 h3).1
      · exact LawfulNaNOrder.not_le_of_lt h3 ((beq_iff _ _).1 h1).1
      · exact LawfulNaNOrder.not_le_of_lt h2 h4
    · intro h
      have h1 : z.re ≤ w.re := (LawfulNaNOrder.not_lt_iff_le hw.1 hz.1).1 fun h' =>
        h (.inl ⟨h', hw.2, hz.2⟩)
      by_cases h2 : w.re ≤ z.re
      · refine .inr ⟨(beq_iff _ _).2 ⟨h1, h2⟩, (LawfulNaNOrder.lt_iff_not_le hz.2 hw.2).2 fun h' =>
          h (.inr ⟨(beq_iff _ _).2 ⟨h2, h1⟩, h'⟩)⟩
      · exact .inl ⟨(LawfulNaNOrder.lt_iff_not_le hz.1 hw.1).2 h2, hz.2, hw.2⟩
  · have := (ok_of_le h).1; rw [hz] at this; cases this
  · have := (ok_of_le h).2; rw [hw] at this; cases this
  · have := (ok_of_lt h).1; rw [hz] at this; cases this
  · have := (ok_of_lt h).2; rw [hw] at this; cases this

/-- NumPy's order on `Complex Float` satisfies the order laws, a NaN being a number with a NaN part.
So the theorems on `max?`, `min?`, `argmax?` and `argmin?` apply to complex arrays. -/
instance : LawfulNaNOrder (Complex Float) :=
  LawfulNaNOrder.complex Float
    (fun x => by show x.isNaN = _; rw [Float.beq_self_eq_not_isNaN]; simp) Float.beq_iff_le_and_le

/-- NumPy's order on `Complex Float32` satisfies the order laws, a NaN being a number with a NaN
part. -/
instance : LawfulNaNOrder (Complex Float32) :=
  LawfulNaNOrder.complex Float32
    (fun x => by show x.isNaN = _; rw [Float32.beq_self_eq_not_isNaN]; simp)
    Float32.beq_iff_le_and_le

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-! ### Reductions along axes given as in the array API -/

theorem shape_reduceAxes (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.reduceAxes φ axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [reduceAxes_eq φ a h, shape_reduce]

/-- The entry of `reduceAxes` at `j` is `φ` of the fiber of `j`. -/
theorem getElem_reduceAxes (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduceAxes φ axis keepdims).shape) :
    (a.reduceAxes φ axis keepdims)[j] =
      φ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_reduceAxes φ a h keepdims ▸ hj))) := by
  rw [getElem_of_eq (reduceAxes_eq φ a h keepdims), getElem_reduce]

theorem reduceNonempty?_eq (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.reduceNonempty? φ axis keepdims = some (a.reduce φ m (length_axisMask h) keepdims) := by
  unfold reduceNonempty?
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i m' h'
    rw [h] at h'
    cases h'
    simp only [hm, ↓reduceIte]

/-- `reduceNonempty?` succeeds exactly when the axes are valid and the fibers are not empty. -/
theorem isSome_reduceNonempty? (φ : NDArray α → β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) :
    (a.reduceNonempty? φ axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 := by
  constructor
  · intro hs
    unfold reduceNonempty? at hs
    split at hs
    · simp at hs
    · rename_i m h
      refine ⟨m, h, fun h0 => ?_⟩
      simp [h0] at hs
  · rintro ⟨m, h, hm⟩
    rw [reduceNonempty?_eq φ a h hm]
    rfl

theorem reduceFoldFirstNonempty?_eq (f : α → α → α) (init : α) (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (hm : (reducedShape m a.shape).size ≠ 0) (keepdims : Bool) :
    a.reduceFoldFirstNonempty? f init axis keepdims =
      some (a.reduce (·.foldFirst f init) m (length_axisMask h) keepdims) := by
  unfold reduceFoldFirstNonempty?
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i m' h'
    rw [h] at h'
    cases h'
    simp only [hm, ↓reduceIte, reduceFoldFirst_eq]

/-- `reduceFoldFirstNonempty?` succeeds exactly when the axes are valid and the fibers are not
empty. -/
theorem isSome_reduceFoldFirstNonempty? (f : α → α → α) (init : α) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.reduceFoldFirstNonempty? f init axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 := by
  constructor
  · intro hs
    unfold reduceFoldFirstNonempty? at hs
    split at hs
    · simp at hs
    · rename_i m h
      refine ⟨m, h, fun h0 => ?_⟩
      simp [h0] at hs
  · rintro ⟨m, h, hm⟩
    rw [reduceFoldFirstNonempty?_eq f init a h hm]
    rfl

/-- A fiber of an array is not empty when the reduced shape has entries. -/
theorem toList_fiber_ne_nil (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) (h : (reducedShape m a.shape).size ≠ 0) :
    (a.fiber m hm j hj).toList ≠ [] := by
  intro h'
  have := congrArg List.length h'
  rw [length_toList, shape_fiber] at this
  exact h this

/-- The reduction along all the axes, without `keepdims`, is the 0-dimensional array of `φ a`. -/
theorem reduce_all (φ : NDArray α → β) (a : NDArray α) :
    a.reduce φ (List.replicate a.ndim true) (by simp) false = scalar (φ a) := by
  rw [reduce_eq_reduceImpl]
  unfold reduceImpl
  simp [List.all_replicate]

/-- Reducing all the axes leaves the whole shape in the fibers. -/
theorem reducedShape_replicate_ndim (a : NDArray α) :
    reducedShape (List.replicate a.ndim true) a.shape = a.shape :=
  reducedShape_all_true (by simp [ndim]) (by simp [List.all_replicate])

/-- When `reduceFoldFirstNonempty?` succeeds, the fibers are not empty and its result is the
reduction with the fold of `f` from the first entry. -/
theorem eq_reduce_of_reduceFoldFirstNonempty? {f : α → α → α} {init : α} {a : NDArray α}
    {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.reduceFoldFirstNonempty? f init axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) :
    (reducedShape m a.shape).size ≠ 0 ∧
      r = a.reduce (·.foldFirst f init) m (length_axisMask h) keepdims := by
  obtain ⟨m', h', hm'⟩ := (isSome_reduceFoldFirstNonempty? f init a axis keepdims).1 (by simp [hr])
  rw [h] at h'
  cases h'
  rw [reduceFoldFirstNonempty?_eq f init a h hm'] at hr
  exact ⟨hm', (Option.some.inj hr).symm⟩

/-! ### Maximum and minimum -/

section MaxMin

variable [LT α] [DecidableLT α] [BEq α] [Inhabited α]

/-- `max?` is the reduction whose entry at `j` is the fold of the fiber of `j` with
`Scalar.maximum` from its first entry (`getElem_reduce`, `foldFirst_eq_foldFirstList`). The fibers
are not empty, so `default` is never used. -/
theorem max?_eq (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0) (keepdims : Bool) :
    a.max? axis keepdims =
      some (a.reduce (·.foldFirst Scalar.maximum default) m (length_axisMask h) keepdims) :=
  reduceFoldFirstNonempty?_eq _ _ a h hm keepdims

/-- `min?` is the reduction whose entry at `j` is the fold of the fiber of `j` with
`Scalar.minimum` from its first entry. -/
theorem min?_eq (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0) (keepdims : Bool) :
    a.min? axis keepdims =
      some (a.reduce (·.foldFirst Scalar.minimum default) m (length_axisMask h) keepdims) :=
  reduceFoldFirstNonempty?_eq _ _ a h hm keepdims

theorem isSome_max? (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.max? axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceFoldFirstNonempty? _ _ a axis keepdims

theorem isSome_min? (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.min? axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceFoldFirstNonempty? _ _ a axis keepdims

theorem max_eq (a : NDArray α) {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (h : a.max? axis keepdims = some r) : a.max axis keepdims = r := by
  unfold max
  split <;> simp_all

theorem min_eq (a : NDArray α) {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (h : a.min? axis keepdims = some r) : a.min axis keepdims = r := by
  unfold min
  split <;> simp_all

/-- When `max?` succeeds, the fibers are not empty. -/
theorem reducedShape_size_ne_zero_of_max? {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray α} (hr : a.max? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) : (reducedShape m a.shape).size ≠ 0 := by
  obtain ⟨m', h', hm'⟩ := (isSome_max? a axis keepdims).1 (by simp [hr])
  rw [h] at h'
  cases h'
  exact hm'

/-- When `min?` succeeds, the fibers are not empty. -/
theorem reducedShape_size_ne_zero_of_min? {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray α} (hr : a.min? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) : (reducedShape m a.shape).size ≠ 0 := by
  obtain ⟨m', h', hm'⟩ := (isSome_min? a axis keepdims).1 (by simp [hr])
  rw [h] at h'
  cases h'
  exact hm'

/-- When `max?` succeeds, its result is the reduction with the fold of `Scalar.maximum`. -/
theorem eq_reduce_of_max? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.max? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) :
    r = a.reduce (·.foldFirst Scalar.maximum default) m (length_axisMask h) keepdims := by
  rw [max?_eq a h (reducedShape_size_ne_zero_of_max? hr h)] at hr
  exact (Option.some.inj hr).symm

/-- When `min?` succeeds, its result is the reduction with the fold of `Scalar.minimum`. -/
theorem eq_reduce_of_min? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.min? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) :
    r = a.reduce (·.foldFirst Scalar.minimum default) m (length_axisMask h) keepdims := by
  rw [min?_eq a h (reducedShape_size_ne_zero_of_min? hr h)] at hr
  exact (Option.some.inj hr).symm

/-- The shape of the result of `max?`: the shape of `a` without the reduced axes, or with axes of
length `1` in their place with `keepdims`. -/
theorem shape_max? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.max? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m) :
    r.shape = reduceShape m a.shape keepdims := by
  rw [eq_reduce_of_max? hr h, shape_reduce]

/-- The shape of the result of `min?`, as for `max?`. -/
theorem shape_min? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.min? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m) :
    r.shape = reduceShape m a.shape keepdims := by
  rw [eq_reduce_of_min? hr h, shape_reduce]

/-- The entry of `max?` at `j` folds the entries of the fiber of `j` with `Scalar.maximum`, in
row-major order, from the first one. -/
theorem getElem_max? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.max? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = foldFirstList Scalar.maximum default (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_max? hr h ▸ hj))).toList := by
  rw [getElem_of_eq (eq_reduce_of_max? hr h), getElem_reduce, foldFirst_eq_foldFirstList]

/-- The entry of `min?` at `j` folds the entries of the fiber of `j` with `Scalar.minimum`, in
row-major order, from the first one. -/
theorem getElem_min? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.min? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = foldFirstList Scalar.minimum default (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_min? hr h ▸ hj))).toList := by
  rw [getElem_of_eq (eq_reduce_of_min? hr h), getElem_reduce, foldFirst_eq_foldFirstList]

/-- The entry of `max?` at `j` is an entry of the fiber of `j`. -/
theorem getElem_max?_mem {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.max? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_max? hr h ▸ hj))).toList := by
  rw [getElem_max? hr h]
  exact foldFirstList_mem _ Scalar.maximum_eq_or _
    (toList_fiber_ne_nil _ _ _ _ _ (reducedShape_size_ne_zero_of_max? hr h))

/-- The entry of `min?` at `j` is an entry of the fiber of `j`. -/
theorem getElem_min?_mem {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.min? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_min? hr h ▸ hj))).toList := by
  rw [getElem_min? hr h]
  exact foldFirstList_mem _ Scalar.minimum_eq_or _
    (toList_fiber_ne_nil _ _ _ _ _ (reducedShape_size_ne_zero_of_min? hr h))

/-- When the fiber of `j` has no NaN, the entry of `max?` at `j` is `≥` all its entries: with
`getElem_max?_mem`, it is a maximum of the fiber. -/
theorem le_getElem_max? [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray α} (hr : a.max? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_max? hr h ▸ hj))).toList, (x == x) = true) :
    ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_max? hr h ▸ hj))).toList, x ≤ r[j] := by
  rw [getElem_max? hr h]
  exact le_foldFirstList_maximum _ hnan

/-- When the fiber of `j` has no NaN, the entry of `min?` at `j` is `≤` all its entries: with
`getElem_min?_mem`, it is a minimum of the fiber. -/
theorem getElem_min?_le [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray α} (hr : a.min? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_min? hr h ▸ hj))).toList, (x == x) = true) :
    ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_min? hr h ▸ hj))).toList, r[j] ≤ x := by
  rw [getElem_min? hr h]
  exact foldFirstList_minimum_le _ hnan

/-- When the fiber of `j` has a NaN, the entry of `max?` at `j` is NaN: NumPy's `max` propagates
NaNs. -/
theorem getElem_max?_nan [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray α} (hr : a.max? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∃ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_max? hr h ▸ hj))).toList, (x == x) = false) :
    (r[j] == r[j]) = false := by
  rw [getElem_max? hr h]
  exact foldFirstList_maximum_nan _ hnan

/-- When the fiber of `j` has a NaN, the entry of `min?` at `j` is NaN. -/
theorem getElem_min?_nan [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray α} (hr : a.min? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∃ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_min? hr h ▸ hj))).toList, (x == x) = false) :
    (r[j] == r[j]) = false := by
  rw [getElem_min? hr h]
  exact foldFirstList_minimum_nan _ hnan

/-- `max?` of all the entries of a nonempty array, without `keepdims`: the 0-dimensional array of
their fold with `Scalar.maximum` in row-major order. With `foldFirstList_mem`,
`le_foldFirstList_maximum` and `foldFirstList_maximum_nan`, it is the largest entry, or NaN if there
is a NaN. -/
theorem max?_none (a : NDArray α) (ha : a.shape.size ≠ 0) :
    a.max? none false = some (scalar (foldFirstList Scalar.maximum default a.toList)) := by
  rw [max?_eq a (axisMask_none a.ndim) (by rw [reducedShape_replicate_ndim]; exact ha), reduce_all,
    foldFirst_eq_foldFirstList]

/-- `min?` of all the entries of a nonempty array, without `keepdims`: the 0-dimensional array of
their fold with `Scalar.minimum` in row-major order. -/
theorem min?_none (a : NDArray α) (ha : a.shape.size ≠ 0) :
    a.min? none false = some (scalar (foldFirstList Scalar.minimum default a.toList)) := by
  rw [min?_eq a (axisMask_none a.ndim) (by rw [reducedShape_replicate_ndim]; exact ha), reduce_all,
    foldFirst_eq_foldFirstList]

end MaxMin

theorem reduceArg?_eq (φ : NDArray α → Nat) (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.reduceArg? φ axis keepdims = some (a.reduce φ m (length_argAxisMask h) keepdims) := by
  unfold reduceArg?
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i m' h'
    rw [h] at h'
    cases h'
    simp only [hm, ↓reduceIte]

/-- `reduceArgBlock` is the reduction with `argBestList better`. -/
theorem reduceArgBlock_eq (better : α → α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (hn : 0 < blockMid a.shape p c) :
    a.reduceArgBlock better m hm keepdims p c hb h1 hn =
      a.reduce (argBestList better ·.toList) m hm keepdims := by
  apply NDArray.ext (by simp [reduceArgBlock])
  intro j hj1 hj2
  have hj : InBounds j (reduceShape m a.shape keepdims) := hj1
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [h1, Nat.div_one] at hdiv
  rw [h1, Nat.mod_one] at hmod
  rw [getElem_reduce, getElem_eq_toArray]
  simp only [reduceArgBlock, toArray, Storage.toArray_ofFn, Array.getElem_ofFn,
    Storage.argRange_eq]
  congr 1
  have hk := inBounds_reduceKept hj
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < (Storage.toArray a.buf).size),
      (Storage.toArray a.buf)[x] = (Storage.toArray a.buf)[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_toList]
    rw [← size_toArray, size_toArray_fiber_block hm hb]
  · intro r hr1 hr2
    simp only [List.getElem_ofFn, NDArray.toList, Array.getElem_toList]
    rw [getElem_toArray_fiber_block a m hm hb]
    simp only [toArray]
    apply hX
    rw [h1, Nat.mul_one, ← hdiv, ← hmod, Nat.add_zero]

theorem reduceArgBest?_eq (better : α → α → Bool) (a : NDArray α) {axis : Option Int}
    {m : List Bool} (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.reduceArgBest? better axis keepdims =
      some (a.reduce (argBestList better ·.toList) m (length_argAxisMask h) keepdims) := by
  unfold reduceArgBest?
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i m' h'
    rw [h] at h'
    cases h'
    simp only [hm, ↓reduceDIte]
    split
    · rw [reduceArgBlock_eq]
    · rfl

/-- `reduceArgBest?` succeeds exactly when the axis is valid and the fibers are not empty. -/
theorem isSome_reduceArgBest? (better : α → α → Bool) (a : NDArray α) (axis : Option Int)
    (keepdims : Bool) :
    (a.reduceArgBest? better axis keepdims).isSome ↔
      ∃ m, argAxisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 := by
  constructor
  · intro hs
    unfold reduceArgBest? at hs
    split at hs
    · simp at hs
    · rename_i m h
      refine ⟨m, h, fun h0 => ?_⟩
      simp [h0] at hs
  · rintro ⟨m, h, hm⟩
    rw [reduceArgBest?_eq better a h hm]
    rfl

/-- When `reduceArgBest?` succeeds, the fibers are not empty and its result is the reduction with `argBestList better`. -/
theorem eq_reduce_of_reduceArgBest? {better : α → α → Bool} {a : NDArray α} {axis : Option Int}
    {keepdims : Bool} {r : NDArray Nat} (hr : a.reduceArgBest? better axis keepdims = some r)
    {m : List Bool} (h : argAxisMask a.ndim axis = some m) :
    (reducedShape m a.shape).size ≠ 0 ∧
      r = a.reduce (argBestList better ·.toList) m (length_argAxisMask h) keepdims := by
  obtain ⟨m', h', hm'⟩ := (isSome_reduceArgBest? better a axis keepdims).1 (by simp [hr])
  rw [h] at h'
  cases h'
  rw [reduceArgBest?_eq better a h hm'] at hr
  exact ⟨hm', (Option.some.inj hr).symm⟩

section ArgMaxMin

variable [LT α] [DecidableLT α] [BEq α]

theorem argmax?_eq (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.argmax? axis keepdims =
      some (a.reduce (argBestList Scalar.argmaxBetter ·.toList) m (length_argAxisMask h)
        keepdims) :=
  reduceArgBest?_eq _ a h hm keepdims

theorem argmin?_eq (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.argmin? axis keepdims =
      some (a.reduce (argBestList Scalar.argminBetter ·.toList) m (length_argAxisMask h)
        keepdims) :=
  reduceArgBest?_eq _ a h hm keepdims

/-- `argmax?` succeeds exactly when the axis is valid and the fibers are not empty. -/
theorem isSome_argmax? (a : NDArray α) (axis : Option Int) (keepdims : Bool) :
    (a.argmax? axis keepdims).isSome ↔
      ∃ m, argAxisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceArgBest? _ a axis keepdims

/-- `argmin?` succeeds exactly when the axis is valid and the fibers are not empty. -/
theorem isSome_argmin? (a : NDArray α) (axis : Option Int) (keepdims : Bool) :
    (a.argmin? axis keepdims).isSome ↔
      ∃ m, argAxisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceArgBest? _ a axis keepdims

/-- The shape of the result of `argmax?`: the shape of `a` without the reduced axis, or with an axis
of length `1` in its place with `keepdims`. -/
theorem shape_argmax? {a : NDArray α} {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (hr : a.argmax? axis keepdims = some r) {m : List Bool} (h : argAxisMask a.ndim axis = some m) :
    r.shape = reduceShape m a.shape keepdims := by
  rw [(eq_reduce_of_reduceArgBest? hr h).2, shape_reduce]

/-- The shape of the result of `argmin?`, as for `argmax?`. -/
theorem shape_argmin? {a : NDArray α} {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (hr : a.argmin? axis keepdims = some r) {m : List Bool} (h : argAxisMask a.ndim axis = some m) :
    r.shape = reduceShape m a.shape keepdims := by
  rw [(eq_reduce_of_reduceArgBest? hr h).2, shape_reduce]

/-- The entry of `argmax?` at `j` is the position of NumPy's `argmax` in the fiber of `j`, listed in
row-major order (`argBestList Scalar.argmaxBetter`). -/
theorem getElem_argmax? {a : NDArray α} {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (hr : a.argmax? axis keepdims = some r) {m : List Bool} (h : argAxisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = argBestList Scalar.argmaxBetter (a.fiber m (length_argAxisMask h)
      (reduceKept m keepdims j) (inBounds_reduceKept (shape_argmax? hr h ▸ hj))).toList := by
  rw [getElem_of_eq (eq_reduce_of_reduceArgBest? hr h).2, getElem_reduce]

/-- The entry of `argmin?` at `j` is the position of NumPy's `argmin` in the fiber of `j`, listed in
row-major order (`argBestList Scalar.argminBetter`). -/
theorem getElem_argmin? {a : NDArray α} {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (hr : a.argmin? axis keepdims = some r) {m : List Bool} (h : argAxisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = argBestList Scalar.argminBetter (a.fiber m (length_argAxisMask h)
      (reduceKept m keepdims j) (inBounds_reduceKept (shape_argmin? hr h ▸ hj))).toList := by
  rw [getElem_of_eq (eq_reduce_of_reduceArgBest? hr h).2, getElem_reduce]

/-- In a fiber without NaN, the entry of `argmax?` is the first position of a maximum of the fiber,
in row-major order. -/
theorem isFirstMax_getElem_argmax? [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.argmax? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∀ x ∈ (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmax? hr h ▸ hj))).toList, (x == x) = true) :
    IsFirstMax (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmax? hr h ▸ hj))).toList r[j] := by
  rw [getElem_argmax? hr h]
  exact isFirstMax_argBestList_argmaxBetter
    (toList_fiber_ne_nil _ _ _ _ _ (eq_reduce_of_reduceArgBest? hr h).1) hnan

/-- In a fiber with a NaN, the entry of `argmax?` is the position of the first NaN, as in NumPy. -/
theorem isFirstNaN_getElem_argmax? [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.argmax? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∃ x ∈ (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmax? hr h ▸ hj))).toList, (x == x) = false) :
    IsFirstNaN (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmax? hr h ▸ hj))).toList r[j] := by
  rw [getElem_argmax? hr h]
  exact isFirstNaN_argBestList_argmaxBetter hnan

/-- In a fiber without NaN, the entry of `argmin?` is the first position of a minimum of the fiber,
in row-major order. -/
theorem isFirstMin_getElem_argmin? [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.argmin? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∀ x ∈ (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmin? hr h ▸ hj))).toList, (x == x) = true) :
    IsFirstMin (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmin? hr h ▸ hj))).toList r[j] := by
  rw [getElem_argmin? hr h]
  exact isFirstMin_argBestList_argminBetter
    (toList_fiber_ne_nil _ _ _ _ _ (eq_reduce_of_reduceArgBest? hr h).1) hnan

/-- In a fiber with a NaN, the entry of `argmin?` is the position of the first NaN, as in NumPy. -/
theorem isFirstNaN_getElem_argmin? [LE α] [LawfulNaNOrder α] {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.argmin? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∃ x ∈ (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmin? hr h ▸ hj))).toList, (x == x) = false) :
    IsFirstNaN (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_argmin? hr h ▸ hj))).toList r[j] := by
  rw [getElem_argmin? hr h]
  exact isFirstNaN_argBestList_argminBetter hnan

/-- `argmax?` of all the entries of a nonempty array, without `keepdims`: the 0-dimensional array of
the position of NumPy's `argmax` in the list of all the entries, in row-major order. By
`isFirstMax_argBestList_argmaxBetter` and `isFirstNaN_argBestList_argmaxBetter`, this is the first
position of a maximum, or of the first NaN if there is one. -/
theorem argmax?_none (a : NDArray α) (ha : a.shape.size ≠ 0) :
    a.argmax? none false = some (scalar (argBestList Scalar.argmaxBetter a.toList)) := by
  have hm : argAxisMask a.ndim none = some (List.replicate a.ndim true) := by rfl
  rw [argmax?_eq a hm (by rw [reducedShape_replicate_ndim]; exact ha)]
  exact congrArg some (reduce_all _ a)

/-- `argmin?` of all the entries of a nonempty array, without `keepdims`: the 0-dimensional array of
the position of NumPy's `argmin` in the list of all the entries, in row-major order. -/
theorem argmin?_none (a : NDArray α) (ha : a.shape.size ≠ 0) :
    a.argmin? none false = some (scalar (argBestList Scalar.argminBetter a.toList)) := by
  have hm : argAxisMask a.ndim none = some (List.replicate a.ndim true) := by rfl
  rw [argmin?_eq a hm (by rw [reducedShape_replicate_ndim]; exact ha)]
  exact congrArg some (reduce_all _ a)

theorem argmax_eq (a : NDArray α) {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (h : a.argmax? axis keepdims = some r) : a.argmax axis keepdims = r := by
  unfold argmax
  split <;> simp_all

theorem argmin_eq (a : NDArray α) {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (h : a.argmin? axis keepdims = some r) : a.argmin axis keepdims = r := by
  unfold argmin
  split <;> simp_all

end ArgMaxMin

@[simp] theorem shape_mapInPlace (f : α → α) (a : NDArray α) : (a.mapInPlace f).shape = a.shape := by
  rfl

@[simp] theorem getElem_mapInPlace (f : α → α) (a : NDArray α) (j : List Nat)
    (hj : InBounds j (a.mapInPlace f).shape) : (a.mapInPlace f)[j] = f (a[j]'(by simpa using hj)) := by
  show Storage.get _ _ _ = f (Storage.get _ _ _)
  simp [mapInPlace]

/-! ### Mean, variance and standard deviation -/

section Mean

variable [FloatOps α] [Add α] [Div α] [Zero α] [PairwiseSumOps α]

theorem mean_eq (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.mean axis keepdims = a.meanMask m (length_axisMask h) keepdims := by
  unfold mean
  split
  · rename_i m' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

/-- `meanMask` is the reduction with `meanAll (runLength m a.shape)`. -/
theorem meanMask_eq (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) :
    a.meanMask m hm keepdims = a.reduce (meanAll (runLength m a.shape)) m hm keepdims := by
  apply NDArray.ext (by simp [meanMask, reduceRuns_eq id (B := none) (by simp)])
  intro j h1 h2
  simp only [meanMask, getElem_mapInPlace]
  rw [getElem_of_eq (reduceRuns_eq id (B := none) (by simp) ..), getElem_reduce, getElem_reduce]
  unfold meanAll
  rw [size_eq_shape_size, shape_fiber, List.map_id]
  rfl

theorem shape_mean (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.mean axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [mean_eq a h, meanMask_eq, shape_reduce]

/-- The entry of `mean` at `j`: the sum of the fiber of `j` in NumPy's order, as by `sum`, divided by
its number of entries. -/
theorem getElem_mean (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.mean axis keepdims).shape) :
    (a.mean axis keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_mean a h keepdims ▸ hj))).meanAll (runLength m a.shape) := by
  rw [getElem_of_eq (mean_eq a h keepdims), getElem_of_eq (meanMask_eq ..), getElem_reduce]

end Mean

section Var

variable [FloatOps α] [Add α] [Sub α] [Mul α] [Div α] [Zero α] [PairwiseSumOps α] [LT α]
  [DecidableLT α] [BEq α]

omit [Sub α] [Mul α] [LT α] [DecidableLT α] [BEq α] in
/-- The entry of `meanBlock` at `j` is the mean of the fiber of `j`, its entries added one by one
(`meanAll 1`). -/
theorem getElem_meanBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (j : List Nat)
    (hj : InBounds j (a.meanBlock m hm keepdims p c hb).shape) :
    (a.meanBlock m hm keepdims p c hb)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by simpa [meanBlock] using hj))).meanAll 1 := by
  simp only [meanBlock, getElem_mapInPlace]
  rw [getElem_reduceBlockWith]
  unfold meanAll
  simp only [sumRuns, Nat.le_refl, ↓reduceIte]
  rw [toList, Array.foldl_toList, Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _),
    size_eq_shape_size, ← size_toArray, size_toArray_fiber_block hm hb]
  simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]

omit [Sub α] [Mul α] [LT α] [DecidableLT α] [BEq α] in
/-- The entry of `meanRunsBlock` at `j` is the mean of the fiber of `j` in NumPy's order. -/
theorem getElem_meanRunsBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (j : List Nat)
    (hj : InBounds j (a.meanRunsBlock m hm keepdims p c hb h1).shape) :
    (a.meanRunsBlock m hm keepdims p c hb h1)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by simpa [meanRunsBlock] using hj))).meanAll (runLength m a.shape) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hrun := runLength_blockMask (s := a.shape) (show p + c + (m.length - p - c) =
    a.shape.length by lia)
  rw [← hb, h1] at hrun
  simp only [↓reduceIte] at hrun
  have hsz : Shape.size (reducedShape m a.shape) = blockMid a.shape p c := by
    rw [hb, reducedShape_blockMask (by lia)]; rfl
  simp only [meanRunsBlock, getElem_mapInPlace]
  rw [getElem_reduceRunsBlock id (by simp)]
  unfold meanAll
  rw [size_eq_shape_size, shape_fiber, hsz]
  simp only [List.map_id, Option.getD_none]

theorem var_eq (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) :
    a.var axis correction keepdims = a.varMask m (length_axisMask h) correction keepdims := by
  unfold var
  split
  · rename_i m' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

/-- `varMask` is the reduction with `varAll (runLength m a.shape)`. -/
theorem varMask_eq (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (c : α)
    (keepdims : Bool) :
    a.varMask m hm c keepdims = a.reduce (varAll (runLength m a.shape) · c) m hm keepdims := by
  have hm' : m.length = a.shape.length := hm
  unfold varMask
  dsimp only
  split
  · rename_i hb
    have hl := le_length_of_eq_blockMask hb
    have hrun := runLength_blockMask (s := a.shape) (show (maskBlock m).1 + (maskBlock m).2 +
      (m.length - (maskBlock m).1 - (maskBlock m).2) = a.shape.length by lia)
    rw [← hb] at hrun
    split
    · rename_i h1
      rw [h1] at hrun
      simp only [↓reduceIte] at hrun
      apply NDArray.ext (by simp [varRunsBlock])
      intro j h₁ h₂
      have hj : InBounds j (reduceShape m a.shape keepdims) := by simpa using h₂
      have hμ := getElem_meanRunsBlock a m hm keepdims _ _ hb h1 j hj
      rw [getElem_reduce, getElem_eq_toArray]
      simp only [varRunsBlock, toArray, Storage.toArray_ofFn, Array.getElem_ofFn]
      rw [Storage.sumRunsRange_eq _ _ (fun hL => by lia)]
      have hy : Storage.get (a.meanRunsBlock m hm keepdims (maskBlock m).1 (maskBlock m).2 hb h1).buf
          (flatIndex (reduceShape m a.shape keepdims) j) (by
            rw [size_buf_meanRunsBlock]
            have := flatIndex_lt_block hm hb hj
            rw [h1, Nat.mul_one] at this
            exact this) =
          (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).meanAll
            (runLength m a.shape) := by
        have e := getElem_eq_toArray (a.meanRunsBlock m hm keepdims (maskBlock m).1 (maskBlock m).2
          hb h1) j (by simpa [meanRunsBlock] using hj)
        rw [Storage.get_eq']
        exact e.symm.trans hμ
      rw [hy, rangeList_eq_toList_fiber_block _ a m hm keepdims hb h1 j hj]
      have hsz : Shape.size (reducedShape m a.shape) =
          blockMid a.shape (maskBlock m).1 (maskBlock m).2 := by
        conv => lhs; rw [hb]
        rw [reducedShape_blockMask (by lia)]
        rfl
      unfold varAll
      simp only [size_eq_shape_size, shape_fiber, hsz, hrun]
    · rename_i h1
      simp only [h1, ↓reduceIte] at hrun
      apply NDArray.ext (by simp)
      intro j h₁ h₂
      have hj : InBounds j (reduceShape m a.shape keepdims) := by simpa using h₂
      have hμ := getElem_meanBlock a m hm keepdims _ _ hb j hj
      rw [getElem_mapInPlace, getElem_reduceBlockWith, getElem_reduce]
      unfold varAll
      simp only [hrun, ← hμ]
      simp only [sumRuns, Nat.le_refl, ↓reduceIte]
      rw [List.foldl_map, toList, Array.foldl_toList,
        Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _), size_eq_shape_size,
        ← size_toArray, size_toArray_fiber_block hm hb]
      simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
      rfl
  · rfl

theorem shape_var (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) :
    (a.var axis correction keepdims).shape = reduceShape m a.shape keepdims := by
  rw [var_eq a h, varMask_eq, shape_reduce]

/-- The entry of `var` at `j`: the variance of the fiber of `j` as NumPy computes it, its sums in
NumPy's order. -/
theorem getElem_var (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.var axis correction keepdims).shape) :
    (a.var axis correction keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_var a h correction keepdims ▸ hj))).varAll
        (runLength m a.shape) correction := by
  rw [getElem_of_eq (var_eq a h correction keepdims), getElem_of_eq (varMask_eq ..), getElem_reduce]

theorem shape_std (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) :
    (a.std axis correction keepdims).shape = reduceShape m a.shape keepdims :=
  shape_var a h correction keepdims

theorem getElem_std (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.std axis correction keepdims).shape) :
    (a.std axis correction keepdims)[j] =
      FloatOps.sqrt ((a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_std a h correction keepdims ▸ hj))).varAll
        (runLength m a.shape) correction) := by
  have hj' : InBounds j (NDArray.sqrt (a.var axis correction keepdims)).shape := hj
  show (NDArray.sqrt (a.var axis correction keepdims))[j]'hj' = _
  rw [getElem_sqrt]
  exact congrArg FloatOps.sqrt (getElem_var a h correction keepdims j hj')

end Var

theorem getElem_line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) (i : Nat) (hi : i < (a.line k hk j hj).length) :
    (a.line k hk j hj)[i] =
      a[j.set k i]'(inBounds_set_of_lt hk hj (by simpa using hi)) := by
  simp [line]

theorem line_congr (a : NDArray α) (k : Nat) (hk : k < a.ndim) {j j' : List Nat} (hjj : j = j')
    (hj : InBounds j (a.shape.set k 1)) : a.line k hk j hj = a.line k hk j' (hjj ▸ hj) := by
  subst hjj; rfl

theorem getElem_lt_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) :
    j[k]'(lt_length_of_inBounds_set hk hj) + (if includeInitial then 0 else 1) < s[k] + 1 := by
  have := hj.getElem_lt k (lt_length_of_inBounds_set hk hj)
  simp only [cumulativeShape, List.getElem_set_self] at this
  split <;> simp_all <;> lia

theorem eq_take_append_getElem_drop {l : List Nat} {k : Nat} (hk : k < l.length) :
    l = l.take k ++ [l[k]] ++ l.drop (k + 1) := by
  rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
    List.take_append_drop]

theorem inBounds_set_parts {s : Shape} {k x : Nat} (hk : k < s.length) {j : List Nat}
    (hj : InBounds j (s.set k x)) :
    InBounds (j.take k) (s.take k) ∧ InBounds (j.drop (k + 1)) (s.drop (k + 1)) := by
  have hjk := lt_length_of_inBounds_set hk hj
  have hl := hj.length_eq
  rw [List.length_set] at hl
  rw [List.set_eq_take_append_singleton_append_drop hk, eq_take_append_getElem_drop hjk] at hj
  exact ⟨(hj.append_left (by simp; lia)).append_left (by simp; lia), hj.append_right (by simp; lia)⟩

/-- The position of a multi-index of `s.set k x`: its coordinates before `k`, at `k` and after `k`
are those of entry `j[k]` of row of a block, viewing `s.set k x` as blocks of `x` rows. -/
theorem flatIndex_set_block {s : Shape} {k : Nat} (hk : k < s.length) (x : Nat) {j : List Nat}
    (hj : InBounds j (s.set k x)) :
    flatIndex (s.set k x) j =
      (flatIndex (s.take k) (j.take k) * x + j[k]'(lt_length_of_inBounds_set hk hj)) *
        blockInner s k 1 + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  have hjk := lt_length_of_inBounds_set hk hj
  have hl := hj.length_eq
  rw [List.length_set] at hl
  conv => lhs; rw [List.set_eq_take_append_singleton_append_drop hk, eq_take_append_getElem_drop hjk]
  rw [flatIndex_append (by simp; lia), flatIndex_append (by simp; lia)]
  simp [blockInner]

/-- The position of a multi-index of `s`, viewing `s` as blocks of `s[k]` rows. -/
theorem flatIndex_eq_block_one {s : Shape} {k : Nat} (hk : k < s.length) {j : List Nat}
    (hj : InBounds j s) :
    flatIndex s j = (flatIndex (s.take k) (j.take k) * s[k] + j[k]'(by rw [hj.length_eq]; exact hk)) *
      blockInner s k 1 + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  have hl := hj.length_eq
  have hjk : k < j.length := by lia
  conv => lhs; arg 1; rw [eq_take_append_getElem_drop hk]
  conv => lhs; arg 2; rw [eq_take_append_getElem_drop hjk]
  rw [flatIndex_append (by simp; lia), flatIndex_append (by simp; lia)]
  simp [blockInner]

theorem getElem_line_block (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) (r : Nat) (hr : r < (a.line k hk j hj).length) :
    (a.line k hk j hj)[r] =
      a.toArray[(flatIndex (a.shape.take k) (j.take k) * a.shape[k] + r) * blockInner a.shape k 1 +
        flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))]'(by
          have hp := inBounds_set_parts hk hj
          rw [size_toArray, size_eq_block a.shape k 1, blockMid_one hk]
          exact Nat.mul_add_mul_add_lt_mul_mul (flatIndex_lt hp.1) (by simpa using hr) (flatIndex_lt hp.2)) := by
  have hr' : r < a.shape[k] := by simpa using hr
  rw [getElem_line, getElem_eq_toArray]
  have hjr : InBounds (j.set k r) a.shape := inBounds_set_of_lt hk hj hr'
  have e := flatIndex_eq_block_one hk hjr
  have hjk : k < j.length := lt_length_of_inBounds_set hk hj
  have e1 : (j.set k r).take k = j.take k := by
    rw [List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
  have e2 : (j.set k r).drop (k + 1) = j.drop (k + 1) := List.drop_set_of_lt (by lia)
  simp only [e1, e2, List.getElem_set_self] at e
  simp only [e]

omit [Storage α] in
/-- The fold of a nonempty prefix of a list, from its first element. -/
theorem foldFirstList_take_succ (f : α → α → α) (init : α) (l : List α) (n : Nat)
    (hn : n < l.length) :
    foldFirstList f init (l.take (n + 1)) =
      Nat.fold n (fun u _ acc => f acc (l[u + 1]'(by lia))) (l[0]'(by lia)) := by
  induction n with
  | zero =>
    cases l with
    | nil => simp at hn
    | cons x xs => simp [foldFirstList]
  | succ n ih =>
    rw [Nat.fold_succ, ← ih (by lia)]
    cases l with
    | nil => simp at hn
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.take_succ_cons, foldFirstList, List.getElem_cons_succ]
      rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by lia)]
      rfl

omit [Storage α] in
theorem foldFirstList_take_succ' (f : α → α → α) (init : α) (l : List α) {m n : Nat}
    (hmn : m = n + 1) (hn : n < l.length) :
    foldFirstList f init (l.take m) =
      Nat.fold n (fun u _ acc => f acc (l[u + 1]'(by lia))) (l[0]'(by lia)) := by
  subst hmn
  exact foldFirstList_take_succ f init l n hn

theorem getElem_toArray_withInitialRows (a : NDArray α) (init : α) (outer L inner : Nat)
    (h : a.shape.size = outer * L * inner) {o t i : Nat} (ho : o < outer) (ht : t < L + 1)
    (hi : i < inner) :
    (Storage.toArray (a.withInitialRows init outer L inner h))[(o * (L + 1) + t) * inner + i]'(by
        simp only [withInitialRows, Storage.toArray_ofFn2, Array.size_ofFn]
        rw [← Nat.mul_assoc]
        exact Nat.mul_add_mul_add_lt_mul_mul ho ht hi) =
      if h0 : t = 0 then init
      else a.toArray[(o * L + (t - 1)) * inner + i]'(by
        rw [size_toArray, h]; exact Nat.mul_add_mul_add_lt_mul_mul ho (by lia) hi) := by
  have hti : t * inner + i < (L + 1) * inner := Nat.mul_add_lt_mul_of_lt_of_lt' ht hi
  have e : (o * (L + 1) + t) * inner + i = (L + 1) * inner * o + (t * inner + i) := by
    rw [Nat.add_mul, Nat.mul_comm ((L + 1) * inner) o, Nat.mul_assoc]
    lia
  have hpos : 0 < (L + 1) * inner := by lia
  have h1 : ((o * (L + 1) + t) * inner + i) / ((L + 1) * inner) = o := by
    rw [e, Nat.mul_add_div hpos, Nat.div_eq_of_lt hti, Nat.add_zero]
  have h2 : ((o * (L + 1) + t) * inner + i) % ((L + 1) * inner) = t * inner + i := by
    rw [e, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hti
  simp only [withInitialRows, Storage.toArray_ofFn2, Array.getElem_ofFn, h1, h2]
  cases t with
  | zero => simp [hi]
  | succ s =>
    have hs : ¬ ((s + 1) * inner + i < inner) := by rw [Nat.succ_mul]; lia
    simp only [hs, ↓reduceDIte, Nat.add_one_ne_zero, Storage.get_eq', toArray]
    congr 1
    rw [Nat.add_sub_cancel, Nat.add_mul (o * L), Nat.succ_mul]
    generalize s * inner = x
    generalize o * L * inner = y
    lia

@[simp] theorem shape_cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) :
    (a.cumulative f init k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial := by
  unfold cumulative
  split <;> rfl

/-- The entry of a cumulative fold at `j` folds, from the first one, the entries of the line through
`j` along `k` whose coordinate is below `j[k]` (at most `j[k]` without `includeInitial`). -/
theorem getElem_cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulative f init k hk includeInitial).shape) :
    (a.cumulative f init k hk includeInitial)[j] =
      foldFirstList f init ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).take
        (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) := by
  have hc : InBounds j (cumulativeShape a.shape k hk includeInitial) := by simpa using hj
  have hj0 : InBounds (j.set k 0) (a.shape.set k 1) := inBounds_set_zero_of_cumulativeShape hc
  have hjk : k < j.length := lt_length_of_inBounds_set hk hc
  have hp := inBounds_set_parts hk hc
  have ho := flatIndex_lt hp.1
  have hi := flatIndex_lt hp.2
  have hlt := getElem_lt_of_cumulativeShape hc
  have e1 : (j.set k 0).take k = j.take k := by
    rw [List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
  have e2 : (j.set k 0).drop (k + 1) = j.drop (k + 1) := List.drop_set_of_lt (by lia)
  -- the entries of the line through `j`
  have hline : ∀ (r : Nat) (hr : r < a.shape[k]),
      (a.line k hk (j.set k 0) hj0)[r]'(by simpa using hr) =
        a.toArray[(flatIndex (a.shape.take k) (j.take k) * a.shape[k] + r) * blockInner a.shape k 1 +
          flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))]'(by
            rw [size_toArray, size_eq_block a.shape k 1, blockMid_one hk]
            exact Nat.mul_add_mul_add_lt_mul_mul ho hr hi) := by
    intro r hr
    rw [getElem_line_block]
    simp only [e1, e2]
  have ho' : flatIndex (a.shape.take k) (j.take k) < blockOuter a.shape k := ho
  have hi' : flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1)) < blockInner a.shape k 1 := hi
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < a.toArray.size),
      a.toArray[x] = a.toArray[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  rw [getElem_eq_toArray]
  unfold cumulative
  split
  · rename_i hinc
    subst hinc
    simp only [↓reduceIte, Nat.add_zero] at hlt ⊢
    have hj' : j[k] < a.shape[k] + 1 := hlt
    have hq := flatIndex_set_block hk (a.shape[k] + 1) (j := j)
      (by simpa [cumulativeShape] using hc)
    have hS := Storage.scanEntry_mk f (blockOuter a.shape k) (a.shape[k] + 1) (blockInner a.shape k 1)
      2 (Storage.toArray (a.withInitialRows init (blockOuter a.shape k) a.shape[k]
        (blockInner a.shape k 1) (by rw [size_eq_block a.shape k 1, blockMid_one hk])))
      (by simp [withInitialRows, Nat.mul_assoc]) ho' hj' hi'
    simp only [toArray, Storage.toArray_scanBlock]
    simp only [cumulativeShape, ↓reduceIte]
    simp only [hq, Array.getElem_ofFn]
    simp only [hS]
    have hW := fun {t : Nat} (ht : t < a.shape[k] + 1) =>
      getElem_toArray_withInitialRows a init (blockOuter a.shape k) a.shape[k] (blockInner a.shape k 1)
        (by rw [size_eq_block a.shape k 1, blockMid_one hk]) ho' ht hi'
    split
    · rename_i h2
      rw [hW hj']
      split
      · rename_i h0
        simp only [h0, List.take_zero]
        rfl
      · rename_i h0
        have h1 : j[k] = 0 + 1 := by lia
        rw [foldFirstList_take_succ' f init _ h1 (by simp; lia)]
        rw [Nat.fold_zero, hline 0 (by lia)]
        simp only [toArray]
        exact hX (by congr 2; lia) _
    · rename_i h2
      have h1 : j[k] = (j[k] - 1) + 1 := by lia
      rw [foldFirstList_take_succ' f init _ h1 (by simp; lia)]
      rw [Nat.fold_congr (show j[k] + 1 - 2 = j[k] - 1 by lia)]
      rw [hW (by lia), hline 0 (by lia)]
      simp only [show ¬ (2 - 1 = 0) by lia, ↓reduceDIte]
      congr 1
      · funext u hu acc
        rw [hW (by lia), hline (u + 1) (by lia)]
        simp only [show ¬ (2 + u = 0) by lia, ↓reduceDIte]
        congr 1
        exact hX (by congr 2; lia) _
  · rename_i hinc
    simp only [Bool.not_eq_true] at hinc
    subst hinc
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    have hj' : j[k] < a.shape[k] := by lia
    have hq := flatIndex_set_block hk (a.shape[k]) (j := j) (by simpa [cumulativeShape] using hc)
    have hS := Storage.scanEntry_mk f (blockOuter a.shape k) a.shape[k] (blockInner a.shape k 1) 1
      (Storage.toArray a.buf) (by rw [← Storage.size_eq, a.size_buf, size_eq_block a.shape k 1,
        blockMid_one hk]) ho' hj' hi'
    simp only [toArray, Storage.toArray_scanBlock]
    simp only [cumulativeShape, Bool.false_eq_true, ↓reduceIte]
    simp only [hq, Array.getElem_ofFn]
    simp only [hS]
    rw [foldFirstList_take_succ _ _ _ _ (by simpa using hj'), hline 0 (by lia)]
    split
    · rename_i h1
      rw [Nat.fold_congr (show j[k] = 0 by lia), Nat.fold_zero]
      simp only [toArray]
      exact hX (by congr 2; lia) _
    · rename_i h1
      rw [Nat.fold_congr (show j[k] + 1 - 1 = j[k] by lia)]
      congr 1
      · funext u hu acc
        rw [hline (u + 1) (by lia)]
        simp only [toArray]
        congr 1
        exact hX (by congr 2; lia) _

@[simp] theorem shape_cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeSum k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  shape_cumulative ..

theorem getElem_cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeSum k hk includeInitial).shape) :
    (a.cumulativeSum k hk includeInitial)[j] =
      foldFirstList (· + ·) 0
        ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) :=
  getElem_cumulative _ _ a k hk includeInitial j hj

@[simp] theorem shape_cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeProd k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  shape_cumulative ..

theorem getElem_cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeProd k hk includeInitial).shape) :
    (a.cumulativeProd k hk includeInitial)[j] =
      foldFirstList (· * ·) 1
        ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) :=
  getElem_cumulative _ _ a k hk includeInitial j hj

theorem atLeast1d_of_ne (a : NDArray α) (h : a.ndim ≠ 0) : a.atLeast1d = a := by
  simp [atLeast1d, h]

/-- On an array with an axis, `cumulative?` succeeds exactly when the axis is valid, and is then
`cumulative`. -/
theorem cumulative?_eq (f : α → α → α) (init : α) (a : NDArray α) {axis : Option Int} {k : Nat}
    (h : cumulativeAxis? a.ndim axis = some k) (hk : k < a.ndim) (includeInitial : Bool) :
    a.cumulative? f init axis includeInitial = some (a.cumulative f init k hk includeInitial) := by
  have h0 : a.ndim ≠ 0 := by lia
  unfold cumulative?
  have e := atLeast1d_of_ne a h0
  split
  · rename_i h'
    rw [e, h] at h'
    cases h'
  · rename_i k' h'
    rw [e, h] at h'
    cases h'
    have hk' : k < a.atLeast1d.ndim := by rw [e]; exact hk
    simp only [hk', ↓reduceDIte, Option.some.injEq]
    congr 1 <;> simp [e]

/-- The entry of `atLeast1d` of a 0-dimensional array is its only entry. -/
theorem getElem_atLeast1d_of_ndim_eq_zero (a : NDArray α) (h : a.ndim = 0) (j : List Nat)
    (hj : InBounds j a.atLeast1d.shape) :
    a.atLeast1d[j] = a[([] : List Nat)]'(show InBounds [] a.shape by
      rw [List.eq_nil_of_length_eq_zero h]; trivial) := by
  have e : a.atLeast1d = a.reshape [1] (by simp [List.eq_nil_of_length_eq_zero h]) := by
    simp [atLeast1d, h]
  rw [getElem_of_eq e, getElem_reshape]
  apply getElem_congr
  have hs : a.shape = [] := List.eq_nil_of_length_eq_zero h
  generalize a.shape = s at hs ⊢
  subst hs
  rfl

/-- `cumulative?` along a valid axis of `a.atLeast1d` (the array, made 1-dimensional if it is
0-dimensional) is `cumulative` of `a.atLeast1d`. With `getElem_cumulative` and
`getElem_atLeast1d_of_ndim_eq_zero`, this also describes the 0-dimensional case. -/
theorem cumulative?_eq_atLeast1d (f : α → α → α) (init : α) (a : NDArray α) {axis : Option Int}
    {k : Nat} (h : cumulativeAxis? a.atLeast1d.ndim axis = some k) (hk : k < a.atLeast1d.ndim)
    (includeInitial : Bool) :
    a.cumulative? f init axis includeInitial =
      some (a.atLeast1d.cumulative f init k hk includeInitial) := by
  unfold cumulative?
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i k' h'
    rw [h] at h'
    cases h'
    simp only [hk, ↓reduceDIte]

theorem ndim_atLeast1d (a : NDArray α) : a.atLeast1d.ndim = Nat.max a.ndim 1 := by
  unfold atLeast1d
  split
  · rename_i h
    simp only [ndim] at h ⊢
    unfold Nat.max
    simp [h]
  · rename_i h
    simp only [ndim] at h ⊢
    unfold Nat.max
    rw [Nat.max_def]
    split <;> lia

theorem lt_of_cumulativeAxis? {n : Nat} {axis : Option Int} {k : Nat}
    (h : cumulativeAxis? n axis = some k) (hn : 1 ≤ n) : k < n := by
  unfold cumulativeAxis? at h
  split at h
  · split at h
    · cases h; lia
    · cases h
  · have := normalizeAxis_lt h
    unfold Nat.max at this
    rw [Nat.max_def] at this
    split at this <;> lia

/-- `cumulative?` succeeds exactly when the axis is valid for the array, counted as a 1-dimensional
array if it is 0-dimensional. -/
theorem isSome_cumulative? (f : α → α → α) (init : α) (a : NDArray α) (axis : Option Int)
    (includeInitial : Bool) :
    (a.cumulative? f init axis includeInitial).isSome =
      (cumulativeAxis? (Nat.max a.ndim 1) axis).isSome := by
  unfold cumulative?
  rw [← ndim_atLeast1d]
  split
  · rename_i h
    simp [h]
  · rename_i k h
    have hk := lt_of_cumulativeAxis? h (by rw [ndim_atLeast1d]; unfold Nat.max; rw [Nat.max_def]; split <;> lia)
    simp [hk, h]

/-! ### Cumulative sums and products in another type -/

/-- The lines of `a.map f` are the lines of `a`, mapped by `f`. -/
theorem line_map (f : α → β) (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) :
    (a.map f).line k hk j hj = (a.line k hk j hj).map f := by
  simp only [line, List.map_ofFn, Function.comp_def, getElem_map]
  rfl

@[simp] theorem shape_cumulativeSumMap [Add β] [Zero β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) :
    (a.cumulativeSumMap f k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  shape_cumulative ..

/-- The entry of `cumulativeSumMap f` at `j` is the sum of the entries, converted by `f`, of the line
through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), from the first one. -/
theorem getElem_cumulativeSumMap [Add β] [Zero β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeSumMap f k hk includeInitial).shape) :
    (a.cumulativeSumMap f k hk includeInitial)[j] =
      foldFirstList (· + ·) 0
        (((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).map f).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) := by
  have hk' : k < (a.map f).ndim := hk
  refine (getElem_cumulativeSum (a.map f) k hk' includeInitial j hj).trans ?_
  congr 2
  exact line_map f a k hk _ _

@[simp] theorem shape_cumulativeProdMap [Mul β] [One β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) :
    (a.cumulativeProdMap f k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  shape_cumulative ..

/-- The entry of `cumulativeProdMap f` at `j` is the product of the entries, converted by `f`, of
the line through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), from the first
one. -/
theorem getElem_cumulativeProdMap [Mul β] [One β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeProdMap f k hk includeInitial).shape) :
    (a.cumulativeProdMap f k hk includeInitial)[j] =
      foldFirstList (· * ·) 1
        (((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).map f).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) := by
  have hk' : k < (a.map f).ndim := hk
  refine (getElem_cumulativeProd (a.map f) k hk' includeInitial j hj).trans ?_
  congr 2
  exact line_map f a k hk _ _

/-- `cumulativeSum?` is `cumulative?` with `+` from `0`. -/
theorem cumulativeSum?_eq [Add α] [Zero α] (a : NDArray α) (axis : Option Int) (includeInitial : Bool) :
    a.cumulativeSum? axis includeInitial = a.cumulative? (· + ·) 0 axis includeInitial := by
  rfl

/-- `cumulativeProd?` is `cumulative?` with `*` from `1`. -/
theorem cumulativeProd?_eq [Mul α] [One α] (a : NDArray α) (axis : Option Int)
    (includeInitial : Bool) :
    a.cumulativeProd? axis includeInitial = a.cumulative? (· * ·) 1 axis includeInitial := by
  rfl

/-- `cumulativeSumMap?` is the cumulative sum of `a.map f`. -/
theorem cumulativeSumMap?_eq_cumulativeSum? [Add β] [Zero β] (f : α → β) (a : NDArray α)
    (axis : Option Int) (includeInitial : Bool) :
    a.cumulativeSumMap? f axis includeInitial = (a.map f).cumulativeSum? axis includeInitial := by
  rfl

/-- `cumulativeProdMap?` is the cumulative product of `a.map f`. -/
theorem cumulativeProdMap?_eq_cumulativeProd? [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option Int) (includeInitial : Bool) :
    a.cumulativeProdMap? f axis includeInitial = (a.map f).cumulativeProd? axis includeInitial := by
  rfl

/-- On an array with an axis, `cumulativeSumMap?` succeeds exactly when the axis is valid, and is
then `cumulativeSumMap`. -/
theorem cumulativeSumMap?_eq [Add β] [Zero β] (f : α → β) (a : NDArray α) {axis : Option Int}
    {k : Nat} (h : cumulativeAxis? a.ndim axis = some k) (hk : k < a.ndim)
    (includeInitial : Bool) :
    a.cumulativeSumMap? f axis includeInitial = some (a.cumulativeSumMap f k hk includeInitial) :=
  cumulative?_eq (a := a.map f) _ _ h hk includeInitial

/-- On an array with an axis, `cumulativeProdMap?` succeeds exactly when the axis is valid, and is
then `cumulativeProdMap`. -/
theorem cumulativeProdMap?_eq [Mul β] [One β] (f : α → β) (a : NDArray α) {axis : Option Int}
    {k : Nat} (h : cumulativeAxis? a.ndim axis = some k) (hk : k < a.ndim)
    (includeInitial : Bool) :
    a.cumulativeProdMap? f axis includeInitial = some (a.cumulativeProdMap f k hk includeInitial) :=
  cumulative?_eq (a := a.map f) _ _ h hk includeInitial

end NDArray

end Numeric
