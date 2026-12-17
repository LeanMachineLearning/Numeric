/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.NDArray.Reduce
import all Numeric.NDArray.Reduce
public import Numeric.Spec.Pairwise
import all Numeric.Pairwise
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Reduce`

The theorems about the definitions of `Numeric.NDArray.Reduce`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Reduce`.

* `shape_reduce`, `getElem_reduce`: the entry of a reduction at `j` is the function of the fiber of
  `j`; `reduceAxes_eq`, `reduceFold_eq`, `reduceFoldFirst_eq` reduce the other forms to it.
* `sum`, `prod`, `all`, `any`: `shape_sum`, `getElem_sum` (NumPy's sum of the fiber, `sumRuns`),
  `shape_prod`, `getElem_prod` (the product of the fiber from `1` in row-major order), `shape_all`,
  `getElem_all` (all the entries of the fiber are true), `shape_any`, `getElem_any`.
  `sum_eq_reduceAxes_foldl`: for an associative and commutative addition, the sums are left folds.
* With a conversion (`dtype`): `shape_sumMap`, `getElem_sumMap`, `shape_prodMap`, `getElem_prodMap`,
  `sumMap?_eq`, `isSome_sumMap?`, `sumMap_eq_sum_map`, and the same for products.
* The code of the sums: `sum_eq_sumImpl`, `sum?_eq_sumImpl?`, `sumMap_eq_sumMapImpl` and
  `sumMap?_eq_sumMapImpl?` are `@[csimp]` theorems, from `reduceRuns_eq`.
-/

public section

universe u v w

namespace Numeric

open Shape

/-! ### Kernels -/

namespace Storage

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

theorem foldRange_eq {δ : Type w} (op : δ → α → δ) (init : δ) (b : Buf α) (lo len : Nat)
    (h : lo + len ≤ size b) :
    foldRange op init b lo len h =
      Nat.fold len (fun r _ acc => op acc ((toArray b)[lo + r]'(by rw [← size_eq]; lia))) init := by
  unfold foldRange
  split
  · rename_i hn
    have hlo : lo.toUSize.toNat = lo := USize.toNat_ofNat_of_lt' (by lia)
    rw [uloop_eq_fold _ _ _ _ len lo.toUSize init (by rw [hlo])]
    simp only [get_eq']
    congr 1
    funext r hr acc
    congr 2
    rw [hlo]
  · simp only [get_eq']

/-- `accumStep` on a buffer given by its entries. -/
theorem toArray_accumStep {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α) (q p : Nat)
    (hq : q < N) (hp : p < size b) (out : {c : Buf β // size c = N}) (G : Fin N → β)
    (hG : toArray out.1 = Array.ofFn G) :
    toArray (accumStep op b q p hq hp out).1 = Array.ofFn fun x : Fin N =>
      if x.1 = q then op q hq (G x) ((toArray b)[p]'(by rw [← size_eq]; exact hp)) else G x := by
  apply Array.ext (by simp [accumStep, hG])
  intro x h₁ h₂
  simp only [accumStep, toArray_set, get_eq', Array.getElem_set, Array.getElem_ofFn]
  split
  · rename_i hx
    subst hx
    simp only [↓reduceIte]
    congr 1
    simp [hG]
  · rename_i hx
    simp only [Ne.symm hx, ↓reduceIte, hG, Array.getElem_ofFn]

theorem toArray_fold_accumStep {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qb pb : Nat) (out : {c : Buf β // size c = N}) (G : Fin N → β)
    (hG : toArray out.1 = Array.ofFn G) : ∀ (len : Nat) (hq : qb + len ≤ N) (hp : pb + len ≤ size b),
    toArray (Nat.fold len (fun i _ out => accumStep op b (qb + i) (pb + i) (by lia) (by lia) out)
      out).1 = Array.ofFn fun x : Fin N =>
        if h : qb ≤ x.1 ∧ x.1 < qb + len then
          op x x.2 (G x) ((toArray b)[pb + (x.1 - qb)]'(by rw [← size_eq]; lia))
        else G x
  | 0, _, _ => by
    simp only [Nat.fold_zero, hG]
    congr 1
    funext x
    simp only [Nat.add_zero]
    split
    · lia
    · rfl
  | len + 1, hq, hp => by
    rw [Nat.fold_succ]
    rw [toArray_accumStep op b _ _ _ _ _ _ (toArray_fold_accumStep op b qb pb out G hG len (by lia)
      (by lia))]
    congr 1
    funext x
    by_cases hx : x.1 = qb + len
    · have e1 : (x.1 = qb + len) = True := eq_true hx
      have e2 : (qb ≤ x.1 ∧ x.1 < qb + len) = False := eq_false (by lia)
      have e3 : (qb ≤ x.1 ∧ x.1 < qb + (len + 1)) = True := eq_true (by lia)
      simp only [e1, e2, e3, ite_true, dite_false, dite_true]
      simp only [hx, Nat.add_sub_cancel_left]
    · have h3 : (qb ≤ x.1 ∧ x.1 < qb + (len + 1)) ↔ (qb ≤ x.1 ∧ x.1 < qb + len) := by lia
      simp only [hx, ↓reduceIte, h3]

theorem accumLoop_eq_fold {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qEnd : USize) (hqEnd : qEnd.toNat ≤ N) (hb : size b < USize.size) :
    ∀ (k : Nat) (q p : USize) (hp : p.toNat + (qEnd.toNat - q.toNat) ≤ size b)
      (out : {c : Buf β // size c = N}) (hk : q.toNat + k = qEnd.toNat),
      accumLoop op b qEnd hqEnd hb q p hp out =
        Nat.fold k (fun i _ out => accumStep op b (q.toNat + i) (p.toNat + i) (by lia) (by lia) out)
          out
  | 0, q, p, hp, out, hk => by
    rw [accumLoop]
    have h : ¬ q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, Nat.fold_zero]
  | k + 1, q, p, hp, out, hk => by
    rw [accumLoop]
    have h : q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hq1 : (q + 1).toNat = q.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := qEnd.toNat_lt_size; lia)
    have hp1 : (p + 1).toNat = p.toNat + 1 := USize.toNat_add_one_of_lt (by lia)
    simp only [h, ↓reduceDIte]
    rw [accumLoop_eq_fold op b qEnd hqEnd hb k (q + 1) (p + 1) _ _ (by lia),
      Nat.fold_congr (Nat.add_comm k 1),
      Nat.fold_add]
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    congr 1
    funext i hi out
    congr 1 <;> lia

theorem accumRow_eq_fold {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qb pb len : Nat) (hq : qb + len ≤ N) (hp : pb + len ≤ size b)
    (out : {c : Buf β // size c = N}) :
    accumRow op b qb pb len hq hp out =
      Nat.fold len (fun i _ out => accumStep op b (qb + i) (pb + i) (by lia) (by lia) out) out := by
  unfold accumRow
  split
  · rename_i h
    have hq' : qb.toUSize.toNat = qb := USize.toNat_ofNat_of_lt' (by lia)
    have hp' : pb.toUSize.toNat = pb := USize.toNat_ofNat_of_lt' (by lia)
    rw [accumLoop_eq_fold _ _ _ _ _ len _ _ _ _ (by rw [hq', USize.toNat_ofNat_of_lt' h.2])]
    congr 1
    funext i hi out
    congr 1 <;> simp [hq', hp']
  · rfl

theorem accumLoop4_eq_fold {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qEnd : USize) (hqEnd : qEnd.toNat ≤ N) (hb : size b < USize.size) (d : USize) :
    ∀ (k : Nat) (q p : USize) (hp : p.toNat + (qEnd.toNat - q.toNat) + 3 * d.toNat ≤ size b)
      (out : {c : Buf β // size c = N}) (hk : q.toNat + k = qEnd.toNat),
      accumLoop4 op b qEnd hqEnd hb d q p hp out =
        Nat.fold k (fun i _ out => accumStep4 op b (q.toNat + i) (p.toNat + i)
          (p.toNat + i + d.toNat) (p.toNat + i + d.toNat + d.toNat)
          (p.toNat + i + d.toNat + d.toNat + d.toNat) (by lia) (by lia) (by lia) (by lia) (by lia)
          out) out
  | 0, q, p, hp, out, hk => by
    rw [accumLoop4]
    have h : ¬ q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, Nat.fold_zero]
  | k + 1, q, p, hp, out, hk => by
    rw [accumLoop4]
    have h : q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hq1 : (q + 1).toNat = q.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := qEnd.toNat_lt_size; lia)
    have hp1 : (p + 1).toNat = p.toNat + 1 := USize.toNat_add_one_of_lt (by lia)
    have h₁ : (p + d).toNat = p.toNat + d.toNat := USize.toNat_add_of_lt (by lia)
    have h₂ : (p + d + d).toNat = p.toNat + d.toNat + d.toNat := by
      rw [USize.toNat_add_of_lt (by lia), h₁]
    have h₃ : (p + d + d + d).toNat = p.toNat + d.toNat + d.toNat + d.toNat := by
      rw [USize.toNat_add_of_lt (by lia), h₂]
    simp only [h, ↓reduceDIte]
    rw [accumLoop4_eq_fold op b qEnd hqEnd hb d k (q + 1) (p + 1) _ _ (by lia),
      Nat.fold_congr (Nat.add_comm k 1), Nat.fold_add]
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    congr 1
    · funext i hi out
      congr 1 <;> lia
    · simp only [h₁, h₂, h₃]

theorem accumRow4_eq_fold {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qb pb len d : Nat) (hq : qb + len ≤ N) (hp : pb + len + 3 * d ≤ size b)
    (out : {c : Buf β // size c = N}) :
    accumRow4 op b qb pb len d hq hp out =
      Nat.fold len (fun i _ out => accumStep4 op b (qb + i) (pb + i) (pb + i + d) (pb + i + d + d)
        (pb + i + d + d + d) (by lia) (by lia) (by lia) (by lia) (by lia) out) out := by
  unfold accumRow4
  split
  · rename_i h
    have hq' : qb.toUSize.toNat = qb := USize.toNat_ofNat_of_lt' (by lia)
    have hp' : pb.toUSize.toNat = pb := USize.toNat_ofNat_of_lt' (by lia)
    have hd' : d.toUSize.toNat = d := USize.toNat_ofNat_of_lt' (by lia)
    rw [accumLoop4_eq_fold _ _ _ _ _ _ len _ _ _ _ (by rw [hq', USize.toNat_ofNat_of_lt' h.2])]
    congr 1
    funext i hi out
    congr 1 <;> simp [hq', hp', hd']
  · rfl

theorem toArray_accumStep4 {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (q p₀ p₁ p₂ p₃ : Nat) (hq : q < N) (h₀ : p₀ < size b) (h₁ : p₁ < size b) (h₂ : p₂ < size b)
    (h₃ : p₃ < size b) (out : {c : Buf β // size c = N}) (G : Fin N → β)
    (hG : toArray out.1 = Array.ofFn G) :
    toArray (accumStep4 op b q p₀ p₁ p₂ p₃ hq h₀ h₁ h₂ h₃ out).1 = Array.ofFn fun x : Fin N =>
      if x.1 = q then
        op q hq (op q hq (op q hq (op q hq (G x)
          ((toArray b)[p₀]'(by rw [← size_eq]; exact h₀)))
          ((toArray b)[p₁]'(by rw [← size_eq]; exact h₁)))
          ((toArray b)[p₂]'(by rw [← size_eq]; exact h₂)))
          ((toArray b)[p₃]'(by rw [← size_eq]; exact h₃))
      else G x := by
  apply Array.ext (by simp [accumStep4, hG])
  intro x h₁ h₂
  simp only [accumStep4, toArray_set, get_eq', Array.getElem_set, Array.getElem_ofFn]
  split
  · rename_i hx
    subst hx
    simp only [↓reduceIte]
    congr 4
    simp [hG]
  · rename_i hx
    simp only [Ne.symm hx, ↓reduceIte, hG, Array.getElem_ofFn]

theorem toArray_fold_accumStep4 {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qb pb d : Nat) (out : {c : Buf β // size c = N}) (G : Fin N → β)
    (hG : toArray out.1 = Array.ofFn G) :
    ∀ (len : Nat) (hq : qb + len ≤ N) (hp : pb + len + 3 * d ≤ size b),
    toArray (Nat.fold len (fun i _ out => accumStep4 op b (qb + i) (pb + i) (pb + i + d)
      (pb + i + d + d) (pb + i + d + d + d) (by lia) (by lia) (by lia) (by lia) (by lia) out)
      out).1 = Array.ofFn fun x : Fin N =>
        if h : qb ≤ x.1 ∧ x.1 < qb + len then
          op x x.2 (op x x.2 (op x x.2 (op x x.2 (G x)
            ((toArray b)[pb + (x.1 - qb)]'(by rw [← size_eq]; lia)))
            ((toArray b)[pb + (x.1 - qb) + d]'(by rw [← size_eq]; lia)))
            ((toArray b)[pb + (x.1 - qb) + d + d]'(by rw [← size_eq]; lia)))
            ((toArray b)[pb + (x.1 - qb) + d + d + d]'(by rw [← size_eq]; lia))
        else G x
  | 0, _, _ => by
    simp only [Nat.fold_zero, hG]
    congr 1
    funext x
    simp only [Nat.add_zero]
    split
    · lia
    · rfl
  | len + 1, hq, hp => by
    rw [Nat.fold_succ]
    rw [toArray_accumStep4 op b _ _ _ _ _ _ _ _ _ _ _ _ (toArray_fold_accumStep4 op b qb pb d out G
      hG len (by lia) (by lia))]
    congr 1
    funext x
    by_cases hx : x.1 = qb + len
    · have e1 : (x.1 = qb + len) = True := eq_true hx
      have e2 : (qb ≤ x.1 ∧ x.1 < qb + len) = False := eq_false (by lia)
      have e3 : (qb ≤ x.1 ∧ x.1 < qb + (len + 1)) = True := eq_true (by lia)
      simp only [e1, e2, e3, ite_true, dite_false, dite_true]
      simp only [hx, Nat.add_sub_cancel_left]
    · have h3 : (qb ≤ x.1 ∧ x.1 < qb + (len + 1)) ↔ (qb ≤ x.1 ∧ x.1 < qb + len) := by lia
      simp only [hx, ↓reduceIte, h3]

theorem toArray_fold_reduceRowStep (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (h1 : inner = 1) (out : {c : Buf β // size c = outer * inner})
    (G : Fin (outer * inner) → β) (hG : toArray out.1 = Array.ofFn G) :
    ∀ (k : Nat) (hk : k ≤ outer),
    toArray (Nat.fold k (fun o ho => reduceRowStep outer n inner r0 cnt op b hr hb h1 o (by lia))
      out).1 = Array.ofFn fun q : Fin (outer * inner) =>
        if q.1 < k then
          Nat.fold cnt (fun r _ acc => op q q.2 acc ((toArray b)[(q / inner * n + (r0 + r)) * inner +
            q % inner]'(by rw [← size_eq]; exact Nat.lt_of_lt_of_le (Nat.div_mul_add_mul_add_mod_lt_mul_mul q.2 (by lia)) hb)))
            (G q)
        else G q
  | 0, _ => by
    rw [Nat.fold_zero, hG]
    simp
  | k + 1, hk => by
    rw [Nat.fold_succ]
    generalize hc : Nat.fold k _ _ = c
    have ih := toArray_fold_reduceRowStep outer n inner r0 cnt op b hr hb h1 out G hG k (by lia)
    rw [hc] at ih
    subst h1
    apply Array.ext (by simp [reduceRowStep, ih])
    intro q h₁ h₂
    simp only [reduceRowStep, toArray_set, get_eq', Array.getElem_set, ih, Array.getElem_ofFn,
      foldRange_eq]
    simp only [Nat.mul_one] at h₂
    by_cases hqk : k = q
    · subst hqk
      simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_add_one, Nat.div_one, Nat.mod_one, Nat.mul_one,
        Nat.add_zero, Nat.add_assoc]
    · simp only [hqk, ↓reduceIte]
      by_cases h : q < k
      · simp [h, show q < k + 1 by lia]
      · simp [h, show ¬ q < k + 1 by lia]

theorem toArray_fold_reduceSliceStep (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (o : Nat) (ho : o < outer) (t0 : Nat)
    (out : {c : Buf β // size c = outer * inner}) (G : Fin (outer * inner) → β) (ht0 : t0 ≤ cnt)
    (hG : toArray out.1 = Array.ofFn fun q : Fin (outer * inner) =>
      if q.1 / inner = o then
        Nat.fold t0 (fun r _ acc => op q q.2 acc ((toArray b)[(q / inner * n + (r0 + r)) * inner +
          q % inner]'(by rw [← size_eq]; exact Nat.lt_of_lt_of_le (Nat.div_mul_add_mul_add_mod_lt_mul_mul q.2 (by lia)) hb)))
          (G q)
      else G q) :
    ∀ (t : Nat) (ht : t0 + t ≤ cnt),
    toArray (Nat.fold t (fun r hr' =>
      reduceSliceStep outer n inner r0 cnt op b hr hb o ho (t0 + r) (by lia)) out).1 =
      Array.ofFn fun q : Fin (outer * inner) =>
        if q.1 / inner = o then
          Nat.fold (t0 + t) (fun r _ acc => op q q.2 acc ((toArray b)[(q / inner * n + (r0 + r)) *
            inner + q % inner]'(by
              rw [← size_eq]; exact Nat.lt_of_lt_of_le (Nat.div_mul_add_mul_add_mod_lt_mul_mul q.2 (by lia)) hb)))
            (G q)
        else G q
  | 0, _ => by
    rw [Nat.fold_zero, hG]
    rfl
  | t + 1, ht => by
    rw [Nat.fold_succ]
    have ih := toArray_fold_reduceSliceStep outer n inner r0 cnt op b hr hb o ho t0 out G ht0 hG t
      (by lia)
    generalize hc : Nat.fold t _ _ = c
    rw [hc] at ih
    unfold reduceSliceStep
    rw [accumRow_eq_fold, toArray_fold_accumStep _ _ _ _ _ _ ih _ (Nat.mul_add_le_mul_of_lt ho)
      (Nat.le_trans (Nat.mul_add_mul_add_le_mul_mul ho (by lia)) hb)]
    congr 1
    funext q
    have hi : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; have := q.2; simp at this)
    by_cases hq : q.1 / inner = o
    · have hm : o * inner ≤ q.1 ∧ q.1 < o * inner + inner := (Nat.mul_le_and_lt_mul_add_iff_div_eq hi).2 hq
      simp only [hm, ↓reduceDIte, hq, ↓reduceIte, and_self, Nat.add_succ, Nat.fold_succ]
      congr 2
      rw [Nat.sub_mul_eq_mod_of_div_eq hq]
    · have hm : ¬ (o * inner ≤ q.1 ∧ q.1 < o * inner + inner) := fun h => hq ((Nat.mul_le_and_lt_mul_add_iff_div_eq hi).1 h)
      simp only [hm, ↓reduceDIte, hq, ↓reduceIte]

theorem toArray_fold_reduceQuadStep (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (o : Nat) (ho : o < outer)
    (out : {c : Buf β // size c = outer * inner})
    (G : Fin (outer * inner) → β) (hG : toArray out.1 = Array.ofFn G) :
    ∀ (g : Nat) (hg : g ≤ cnt / 4),
    toArray (Nat.fold g (fun g' hg' => reduceQuadStep outer n inner r0 cnt op b hr hb o ho g' (by lia))
      out).1 = Array.ofFn fun q : Fin (outer * inner) =>
        if q.1 / inner = o then
          Nat.fold (g * 4) (fun r _ acc => op q q.2 acc ((toArray b)[(q / inner * n + (r0 + r)) *
            inner + q % inner]'(by
              have := Nat.div_add_mod' cnt 4
              rw [← size_eq]; exact Nat.lt_of_lt_of_le (Nat.div_mul_add_mul_add_mod_lt_mul_mul q.2 (by lia)) hb)))
            (G q)
        else G q
  | 0, _ => by
    rw [Nat.fold_zero, hG]
    simp
  | g + 1, hg => by
    rw [Nat.fold_succ]
    have hcnt := Nat.div_add_mod' cnt 4
    have h4 : g * 4 + 4 ≤ cnt := by lia
    have ih := toArray_fold_reduceQuadStep outer n inner r0 cnt op b hr hb o ho out G hG g (by lia)
    generalize hc : Nat.fold g _ _ = c
    rw [hc] at ih
    unfold reduceQuadStep
    have hrow := Nat.mul_add_mul_add_le_mul_mul (inner := inner) ho (show r0 + 4 * g + 3 < n by lia)
    rw [show o * n + (r0 + 4 * g + 3) = o * n + (r0 + 4 * g) + 3 by lia, Nat.add_mul] at hrow
    rw [accumRow4_eq_fold, toArray_fold_accumStep4 _ _ _ _ _ _ _ ih _ (Nat.mul_add_le_mul_of_lt ho)
      (by lia)]
    congr 1
    funext q
    have hi : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; have := q.2; simp at this)
    by_cases hq : q.1 / inner = o
    · have hm : o * inner ≤ q.1 ∧ q.1 < o * inner + inner := (Nat.mul_le_and_lt_mul_add_iff_div_eq hi).2 hq
      simp only [hm, ↓reduceDIte, hq, ↓reduceIte, and_self]
      rw [Nat.fold_congr (show (g + 1) * 4 = g * 4 + 3 + 1 by lia), Nat.fold_succ, Nat.fold_succ,
        Nat.fold_succ, Nat.fold_succ]
      have hmod := Nat.sub_mul_eq_mod_of_div_eq hq
      have e : ∀ j, (o * n + (r0 + (g * 4 + j))) * inner = (o * n + (r0 + 4 * g)) * inner + j * inner := by
        intro j
        rw [show o * n + (r0 + (g * 4 + j)) = o * n + (r0 + 4 * g) + j by lia, Nat.add_mul]
      have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < (toArray b).size),
          (toArray b)[x] = (toArray b)[y]'(hxy ▸ hx) := by
        intro x y hxy hx; subst hxy; rfl
      congr 1
      · congr 1
        · congr 1
          · congr 1
            exact hX (by rw [hmod, Nat.mul_comm g 4]) _
          · exact hX (by
              rw [hmod, e 1]; generalize (o * n + (r0 + 4 * g)) * inner = A; lia) _
        · exact hX (by rw [hmod, e 2]; generalize (o * n + (r0 + 4 * g)) * inner = A; lia) _
      · exact hX (by rw [hmod, e 3]; generalize (o * n + (r0 + 4 * g)) * inner = A; lia) _
    · have hm : ¬ (o * inner ≤ q.1 ∧ q.1 < o * inner + inner) := fun h => hq ((Nat.mul_le_and_lt_mul_add_iff_div_eq hi).1 h)
      simp only [hm, ↓reduceDIte, hq, ↓reduceIte]

theorem toArray_reduceBlock (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (out : Buf β) (hout : size out = outer * inner) :
    toArray (reduceBlock outer n inner r0 cnt op b hr hb out hout) =
      Array.ofFn fun q : Fin (outer * inner) =>
        Nat.fold cnt (fun r _ acc => op q q.2 acc ((toArray b)[(q / inner * n + (r0 + r)) * inner +
            q % inner]'(by rw [← size_eq]; exact Nat.lt_of_lt_of_le (Nat.div_mul_add_mul_add_mod_lt_mul_mul q.2 (by lia)) hb)))
          ((toArray out)[q]'(by rw [← size_eq, hout]; exact q.2)) := by
  have hG : toArray out = Array.ofFn fun q : Fin (outer * inner) =>
      (toArray out)[q]'(by rw [← size_eq, hout]; exact q.2) := by
    apply Array.ext (by simp [← size_eq, hout])
    intro i h₁ h₂
    simp
  unfold reduceBlock
  split
  · rename_i h1
    rw [ufold_eq_fold]
    rw [toArray_fold_reduceRowStep outer n inner r0 cnt op b hr hb h1 ⟨out, hout⟩ _ hG outer
      (Nat.le_refl _)]
    congr 1
    funext q
    have : q.1 < outer := by
      have := q.2
      have e : outer * inner = outer := by rw [h1, Nat.mul_one]
      lia
    simp only [this, ↓reduceIte]
  · rename_i h1
    simp only [ufold_eq_fold]
    have hcnt := Nat.div_add_mod' cnt 4
    have key : ∀ (k : Nat) (hk : k ≤ outer),
        toArray (Nat.fold k (fun o ho out => Nat.fold (cnt % 4)
          (fun r hr' => reduceSliceStep outer n inner r0 cnt op b hr hb o (by lia) (cnt / 4 * 4 + r)
            (by lia))
          (Nat.fold (cnt / 4) (reduceQuadStep outer n inner r0 cnt op b hr hb o (by lia)) out))
          (⟨out, hout⟩ : {c : Buf β // size c = outer * inner})).1 =
        Array.ofFn fun q : Fin (outer * inner) =>
          if q.1 / inner < k then
            Nat.fold cnt (fun r _ acc => op q q.2 acc ((toArray b)[(q / inner * n + (r0 + r)) *
              inner + q % inner]'(by
                rw [← size_eq]; exact Nat.lt_of_lt_of_le (Nat.div_mul_add_mul_add_mod_lt_mul_mul q.2 (by lia)) hb)))
              ((toArray out)[q]'(by rw [← size_eq, hout]; exact q.2))
          else (toArray out)[q]'(by rw [← size_eq, hout]; exact q.2) := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.fold_zero]; exact hG.trans (by simp)
      | succ k ih =>
        intro hk
        rw [Nat.fold_succ]
        have hquad := toArray_fold_reduceQuadStep outer n inner r0 cnt op b hr hb k (by lia) _ _
          (ih (by lia)) (cnt / 4) (Nat.le_refl _)
        rw [toArray_fold_reduceSliceStep outer n inner r0 cnt op b hr hb k (by lia) (cnt / 4 * 4) _ _
          (by lia) hquad (cnt % 4) (by lia)]
        congr 1
        funext q
        by_cases hq : q.1 / inner = k
        · simp only [hq, ↓reduceIte, Nat.lt_irrefl, Nat.lt_add_one]
          rw [Nat.fold_congr hcnt]
        · simp only [hq, ↓reduceIte]
          by_cases h : q.1 / inner < k
          · simp [h, show q.1 / inner < k + 1 by lia]
          · simp [h, show ¬ q.1 / inner < k + 1 by lia]
    rw [key outer (Nat.le_refl _)]
    congr 1
    funext q
    simp only [Nat.div_lt_of_lt_mul' q.2, ↓reduceIte]

end Storage

/-! ### Blocks of axes -/

theorem reducedShape_replicate_false : ∀ {d : Nat} {s : Shape},
    reducedShape (List.replicate d false) s = []
  | 0, s => by cases s <;> rfl
  | _ + 1, [] => rfl
  | d + 1, n :: s => by rw [List.replicate_succ, reducedShape, reducedShape_replicate_false]

theorem reducedShape_blockMask : ∀ {p c d : Nat} {s : Shape}, p + c + d = s.length →
    reducedShape (blockMask p c d) s = (s.drop p).take c
  | 0, 0, d, s, _ => by rw [blockMask_zero_zero, reducedShape_replicate_false]; simp
  | 0, c + 1, d, n :: s, h => by
    rw [blockMask_zero_succ, reducedShape, reducedShape_blockMask (p := 0) (by simp at h; lia)]
    simp
  | p + 1, c, d, n :: s, h => by
    rw [blockMask_succ_left, reducedShape, reducedShape_blockMask (by simp at h; lia)]
    simp
  | 0, _ + 1, _, [], h => by simp at h
  | _ + 1, _, _, [], h => by simp at h

theorem interleave_replicate_false : ∀ {d : Nat} {j : List Nat}, j.length = d →
    interleave (List.replicate d false) j [] = j
  | 0, [], _ => rfl
  | d + 1, x :: j, h => by
    rw [List.replicate_succ, interleave, interleave_replicate_false (by simpa using h)]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem interleave_blockMask : ∀ {p c d : Nat} {j k : List Nat}, j.length = p + d →
    k.length = c → interleave (blockMask p c d) j k = j.take p ++ k ++ j.drop p
  | 0, 0, d, j, [], hj, _ => by rw [blockMask_zero_zero, interleave_replicate_false (by lia)]; simp
  | 0, c + 1, d, j, x :: k, hj, hk => by
    rw [blockMask_zero_succ, interleave, interleave_blockMask (p := 0) hj (by simpa using hk)]
    simp
  | p + 1, c, d, x :: j, k, hj, hk => by
    rw [blockMask_succ_left, interleave, interleave_blockMask (by simp at hj; lia) hk]
    simp
  | 0, 0, _, _, _ :: _, _, hk => by simp at hk
  | 0, _ + 1, _, _, [], _, hk => by simp at hk
  | _ + 1, _, _, [], _, hj, _ => by simp at hj; lia

theorem dropMasked_replicate_false : ∀ {d : Nat} {j : List Nat}, j.length = d →
    dropMasked (List.replicate d false) j = j
  | 0, [], _ => rfl
  | d + 1, x :: j, h => by
    rw [List.replicate_succ, dropMasked, dropMasked_replicate_false (by simpa using h)]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem dropMasked_blockMask : ∀ {p c d : Nat} {j : List Nat}, j.length = p + c + d →
    dropMasked (blockMask p c d) j = j.take p ++ j.drop (p + c)
  | 0, 0, d, j, h => by rw [blockMask_zero_zero, dropMasked_replicate_false (by lia)]; simp
  | 0, c + 1, d, x :: j, h => by
    rw [blockMask_zero_succ, dropMasked, dropMasked_blockMask (p := 0) (by simp at h; lia)]
    simp
  | p + 1, c, d, x :: j, h => by
    rw [blockMask_succ_left, dropMasked, dropMasked_blockMask (by simp at h; lia)]
    simp [show p + 1 + c = p + c + 1 by lia]
  | 0, _ + 1, _, [], h => by simp at h; lia
  | _ + 1, _, _, [], h => by simp at h; lia

theorem flatIndex_block (s : Shape) (p c : Nat) {x k z : List Nat} (hx : x.length = p)
    (hk : k.length = ((s.drop p).take c).length) (hp : p ≤ s.length) :
    flatIndex s (x ++ k ++ z) =
      (flatIndex (s.take p) x * size ((s.drop p).take c) + flatIndex ((s.drop p).take c) k) *
        size (s.drop (p + c)) + flatIndex (s.drop (p + c)) z := by
  conv => lhs; arg 1; rw [eq_append_block s p c]
  rw [flatIndex_append (by simp [hx, hk]; lia), flatIndex_append (by simp [hx]; lia)]

theorem inBounds_take_drop {j : List Nat} {A B : Shape} {p : Nat} (hp : A.length = p)
    (h : InBounds j (A ++ B)) : InBounds (j.take p) A ∧ InBounds (j.drop p) B := by
  have hl := h.length_eq
  simp only [List.length_append] at hl
  rw [← List.take_append_drop p j] at h
  have e : (j.take p).length = A.length := by simp; lia
  exact ⟨h.append_left e, h.append_right e⟩

theorem flatIndex_zero_of_inBounds_replicate_one {c : Nat} {y : List Nat}
    (h : InBounds y (List.replicate c 1)) : flatIndex (List.replicate c 1) y = 0 := by
  have := flatIndex_lt h
  rw [size_replicate_one] at this
  lia

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

@[simp] theorem shape_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) : (a.fiber m hm j hj).shape = reducedShape m a.shape := by
  simp [fiber]

@[simp] theorem getElem_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) (k : List Nat)
    (hk : InBounds k (a.fiber m hm j hj).shape) :
    (a.fiber m hm j hj)[k] = a[interleave m j k]'(inBounds_interleave hm hj (by simpa using hk)) :=
  getElem_gatherCert ..

theorem keptShape_all_true : {m : List Bool} → {s : Shape} → m.all id = true → keptShape m s = []
  | [], _, _ => by simp [keptShape]
  | true :: m, _ :: s, h => by simp only [keptShape]; exact keptShape_all_true (by simpa using h)
  | true :: _, [], _ => by simp [keptShape]
  | false :: _, _, h => by simp at h

theorem reducedShape_all_true : {m : List Bool} → {s : Shape} → m.length = s.length →
    m.all id = true → reducedShape m s = s
  | [], [], _, _ => rfl
  | true :: m, _ :: s, hl, h => by
    simp only [reducedShape, List.cons.injEq, true_and]
    exact reducedShape_all_true (by simpa using hl) (by simpa using h)
  | false :: _, _, _, h => by simp at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem interleave_all_true : {m : List Bool} → {k : List Nat} → m.all id = true →
    k.length = m.length → interleave m [] k = k
  | [], [], _, _ => rfl
  | true :: m, k :: ks, h, hl => by
    simp only [interleave, List.cons.injEq, true_and]
    exact interleave_all_true (by simpa using h) (by simpa using hl)
  | false :: _, _, h, _ => by simp at h
  | true :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, hl => by simp at hl

/-- When every axis is reduced, the fiber of the only output index is the array itself. -/
theorem fiber_all_true (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (h : m.all id = true)
    (hj : InBounds [] (keptShape m a.shape)) : a.fiber m hm [] hj = a := by
  refine NDArray.ext (by rw [shape_fiber]; exact reducedShape_all_true hm h) fun k hk hk' => ?_
  rw [getElem_fiber]
  exact getElem_congr (interleave_all_true h (by rw [hk'.length_eq, hm]; rfl)) _

theorem fiber_congr (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) {j j' : List Nat}
    (h : j = j') (hj : InBounds j (keptShape m a.shape)) :
    a.fiber m hm j hj = a.fiber m hm j' (h ▸ hj) := by
  subst h; rfl

@[simp] theorem shape_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.reduce φ m hm keepdims).shape = reduceShape m a.shape keepdims := by
  unfold reduce
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp [scalar, full, reduceShape, h.2, keptShape_all_true h.1]
  · rfl

/-- The entry of a reduction at `j` is `φ` of the fiber of `j`. -/
theorem getElem_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduce φ m hm keepdims).shape) :
    (a.reduce φ m hm keepdims)[j] =
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept (by rwa [shape_reduce] at hj))) := by
  have hj' : InBounds j (reduceShape m a.shape keepdims) := by rwa [shape_reduce] at hj
  by_cases h : (m.all id && !keepdims) = true
  · have e : a.reduce φ m hm keepdims = scalar (φ a) := by
      unfold reduce; simp only [h, ↓reduceIte]
    rw [getElem_of_eq e, getElem_scalar]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have hk : reduceKept m keepdims j = [] := by
      have := (inBounds_reduceKept hj').length_eq
      rw [keptShape_all_true h.1] at this
      exact List.eq_nil_of_length_eq_zero this
    rw [fiber_congr a m hm hk, fiber_all_true a m hm h.1]
  · have e : a.reduce φ m hm keepdims = ofFn (reduceShape m a.shape keepdims) fun j hj =>
        φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)) := by
      unfold reduce; simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [getElem_of_eq e, getElem_ofFn]

/-- `reduceAxes` is `reduce` with the mask of the axes. -/
theorem reduceAxes_eq (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.reduceAxes φ axis keepdims = a.reduce φ m (length_axisMask h) keepdims := by
  unfold reduceAxes
  split
  · rename_i m' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

/-- Without axes, the reduction is along all of them. -/
theorem axisMask_none (n : Nat) : axisMask n none = some (List.replicate n true) := by rfl

/-- A reduction over all axes, without `keepdims`, is the 0-dimensional array of `φ a`. -/
theorem reduceAxes_none (φ : NDArray α → β) (a : NDArray α) :
    a.reduceAxes φ none false = scalar (φ a) := by
  rw [reduceAxes_eq φ a (axisMask_none a.ndim)]
  unfold reduce
  simp [List.all_replicate]

/-- The position of an output entry of a reduction along a block: `o * inner + i`, where `o` and
`i` are the positions of its coordinates before and after the block. -/
theorem flatIndex_reduceShape_block {m : List Bool} {s : Shape} {p c : Nat}
    (hm : m.length = s.length) (hb : m = blockMask p c (m.length - p - c)) {keepdims : Bool}
    {j : List Nat} (hj : InBounds j (reduceShape m s keepdims)) :
    flatIndex (reduceShape m s keepdims) j =
      flatIndex (s.take p) ((reduceKept m keepdims j).take p) * blockInner s p c +
        flatIndex (s.drop (p + c)) ((reduceKept m keepdims j).drop p) := by
  have hl := le_length_of_eq_blockMask hb
  unfold reduceShape reduceKept at *
  split
  · rename_i hk
    simp only [hk, ↓reduceIte] at hj
    rw [hb] at hj ⊢
    rw [keepdimsShape_blockMask (by lia)] at hj ⊢
    have hlen := hj.length_eq
    simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop] at hlen
    rw [dropMasked_blockMask (by lia)]
    have hsplit := eq_append_block j p c
    conv => lhs; arg 2; rw [hsplit]
    have hj' := hj
    rw [hsplit] at hj'
    have h1 : (j.take p).length = (s.take p).length := by simp; lia
    have h2 : ((j.drop p).take c).length = (List.replicate c 1).length := by simp; lia
    have hB := (hj'.append_left (by simp [h1, h2])).append_right h1
    rw [flatIndex_append (by simp [h1, h2]), flatIndex_append h1,
      flatIndex_zero_of_inBounds_replicate_one hB, size_replicate_one, Nat.mul_one, Nat.add_zero]
    have hp : (j.take p).length = p := by simp; lia
    rw [List.take_left' hp, List.drop_left' hp]
    rfl
  · rename_i hk
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at hj ⊢
    rw [hb] at hj
    rw [keptShape_blockMask (by lia)] at hj
    have hlen := hj.length_eq
    simp only [List.length_append, List.length_take, List.length_drop] at hlen
    rw [hb, keptShape_blockMask (by lia)]
    conv => lhs; arg 2; rw [← List.take_append_drop p j]
    rw [flatIndex_append (by simp; lia)]
    rfl

/-- The entries of a fiber along a block of axes: entry `r` of the fiber of `j` is entry
`(o * n + r) * inner + i` of `a`, where `o` and `i` are the positions of the coordinates of `j`
before and after the block. -/
theorem getElem_toArray_fiber_block (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) (r : Nat) (hr : r < (a.fiber m hm j hj).toArray.size) :
    (a.fiber m hm j hj).toArray[r] =
      a.toArray[(flatIndex (a.shape.take p) (j.take p) * blockMid a.shape p c + r) *
        blockInner a.shape p c + flatIndex (a.shape.drop (p + c)) (j.drop p)]'(by
          have hl := le_length_of_eq_blockMask hb
          have hm' : m.length = a.shape.length := hm
          have hj' := hj
          rw [hb, keptShape_blockMask (by lia)] at hj'
          have h12 := inBounds_take_drop (p := p) (by rw [List.length_take]; lia) hj'
          have h1 := flatIndex_lt h12.1
          have h2 := flatIndex_lt h12.2
          rw [size_toArray, size_eq_block a.shape p c]
          have hr' : r < blockMid a.shape p c := by
            rw [size_toArray, shape_fiber, hb, reducedShape_blockMask (by lia)] at hr
            exact hr
          exact Nat.mul_add_mul_add_lt_mul_mul h1 hr' h2) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hr' : r < Shape.size (reducedShape m a.shape) := by
    rw [size_toArray, shape_fiber] at hr
    exact hr
  rw [getElem_toArray, getElem_fiber, getElem_eq_toArray]
  have hk : InBounds (unflattenIndex (reducedShape m a.shape) r) (reducedShape m a.shape) :=
    inBounds_unflattenIndex hr'
  have hj' := hj
  rw [hb, keptShape_blockMask (by lia)] at hj'
  have hlen := hj'.length_eq
  simp only [List.length_append, List.length_take, List.length_drop] at hlen
  have hred : reducedShape m a.shape = (a.shape.drop p).take c := by
    rw [hb, reducedShape_blockMask (by lia)]
  have hi : ∀ k : List Nat, k.length = c → interleave m j k = j.take p ++ k ++ j.drop p := by
    intro k hk
    rw [hb]
    exact interleave_blockMask (by lia) hk
  have hkc : (unflattenIndex (reducedShape m a.shape) r).length = c := by
    rw [hk.length_eq, hred, List.length_take, List.length_drop]
    lia
  have e : flatIndex a.shape (interleave m j (unflattenIndex (a.fiber m hm j hj).shape r)) =
      (flatIndex (a.shape.take p) (j.take p) * blockMid a.shape p c + r) *
        blockInner a.shape p c + flatIndex (a.shape.drop (p + c)) (j.drop p) := by
    rw [shape_fiber, hi _ hkc]
    have := flatIndex_block a.shape p c (x := j.take p) (z := j.drop p)
      (k := unflattenIndex (reducedShape m a.shape) r) (by rw [List.length_take]; lia)
      (by rw [hkc, List.length_take, List.length_drop]; lia) (by lia)
    rw [this, ← hred, flatIndex_unflattenIndex hr', hred]
    rfl
  simp only [e]

/-- `reduceBlockWith` keeps the shape of the reduction. -/
@[simp] theorem shape_reduceBlockWith (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (r0 cnt : Nat)
    (hr : r0 + cnt ≤ blockMid a.shape p c) (out : Storage.Buf β)
    (hout : Storage.size out = blockOuter a.shape p * blockInner a.shape p c)
    (op : (q : Nat) → q < blockOuter a.shape p * blockInner a.shape p c → β → α → β) :
    (a.reduceBlockWith m hm keepdims p c hb r0 cnt hr out hout op).shape =
      reduceShape m a.shape keepdims := by
  rfl

theorem flatIndex_lt_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim) {p c : Nat}
    (hb : m = blockMask p c (m.length - p - c)) {keepdims : Bool} {j : List Nat}
    (hj : InBounds j (reduceShape m a.shape keepdims)) :
    flatIndex (reduceShape m a.shape keepdims) j < blockOuter a.shape p * blockInner a.shape p c := by
  rw [← size_reduceShape_block hm hb keepdims]
  exact flatIndex_lt hj

theorem lt_size_toArray_fiber_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) {j : List Nat}
    (hj : InBounds j (keptShape m a.shape)) {r : Nat} (hr : r < blockMid a.shape p c) :
    r < (a.fiber m hm j hj).toArray.size := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  rw [size_toArray, shape_fiber, hb, reducedShape_blockMask (by lia)]
  exact hr

theorem flatIndex_divmod_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) {keepdims : Bool} {j : List Nat}
    (hj : InBounds j (reduceShape m a.shape keepdims)) :
    flatIndex (reduceShape m a.shape keepdims) j / blockInner a.shape p c =
        flatIndex (a.shape.take p) ((reduceKept m keepdims j).take p) ∧
      flatIndex (reduceShape m a.shape keepdims) j % blockInner a.shape p c =
        flatIndex (a.shape.drop (p + c)) ((reduceKept m keepdims j).drop p) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hq := flatIndex_reduceShape_block hm' hb hj
  have hk := inBounds_reduceKept hj
  have hkept : keptShape m a.shape = a.shape.take p ++ a.shape.drop (p + c) := by
    rw [hb]; exact keptShape_blockMask (by lia)
  rw [hkept] at hk
  have hB : flatIndex (a.shape.drop (p + c)) ((reduceKept m keepdims j).drop p) <
      blockInner a.shape p c :=
    flatIndex_lt (inBounds_take_drop (p := p) (by rw [List.length_take]; lia) hk).2
  constructor
  · rw [hq, Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) hB),
      Nat.div_eq_of_lt hB, Nat.add_zero]
  · rw [hq, Nat.mul_add_mod_of_lt hB]

/-- The entry of `reduceBlockWith` at `j`, at position `q` of the result, is the fold of `op q`
from `out[q]` over the entries `r0, …, r0 + cnt - 1` of the fiber of `j`. -/
theorem getElem_reduceBlockWith (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (r0 cnt : Nat)
    (hr : r0 + cnt ≤ blockMid a.shape p c) (out : Storage.Buf β)
    (hout : Storage.size out = blockOuter a.shape p * blockInner a.shape p c)
    (op : (q : Nat) → q < blockOuter a.shape p * blockInner a.shape p c → β → α → β)
    (j : List Nat) (hj : InBounds j (a.reduceBlockWith m hm keepdims p c hb r0 cnt hr out hout op).shape) :
    (a.reduceBlockWith m hm keepdims p c hb r0 cnt hr out hout op)[j] =
      Nat.fold cnt (fun r _ acc => op (flatIndex (reduceShape m a.shape keepdims) j)
          (flatIndex_lt_block hm hb (by simpa using hj)) acc
          ((a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept (by simpa using hj))).toArray[r0 + r]'(
            lt_size_toArray_fiber_block hm hb _ (by lia))))
        ((Storage.toArray out)[flatIndex (reduceShape m a.shape keepdims) j]'(by
          rw [← Storage.size_eq, hout]; exact flatIndex_lt_block hm hb (by simpa using hj))) := by
  have hj' : InBounds j (reduceShape m a.shape keepdims) := by simpa using hj
  have hk := inBounds_reduceKept hj'
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj'
  rw [getElem_eq_toArray]
  simp only [reduceBlockWith, toArray, Storage.toArray_reduceBlock, Array.getElem_ofFn]
  congr 1
  funext r hr' acc
  congr 1
  have hf := getElem_toArray_fiber_block a m hm hb (reduceKept m keepdims j) hk (r0 + r)
    (lt_size_toArray_fiber_block hm hb _ (by lia))
  simp only [toArray] at hf
  rw [hf]
  simp only [hdiv, hmod]

theorem foldFirst_eq_fold (x : NDArray α) (f : α → α → α) (init : α) (n : Nat)
    (hn : x.toArray.size = n + 1) :
    x.foldFirst f init =
      Nat.fold n (fun i h acc => f acc (x.toArray[i + 1]'(by lia))) (x.toArray[0]'(by lia)) := by
  have hs : Storage.size x.buf = n + 1 := by rw [Storage.size_eq]; exact hn
  unfold foldFirst Storage.foldFirst
  simp only [hs, Nat.zero_lt_succ, ↓reduceDIte, ufold_eq_fold, Storage.get_eq']
  rw [Nat.fold_congr (show Storage.size x.buf - 1 = n by lia)]
  rfl

theorem size_toArray_fiber_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) {j : List Nat}
    (hj : InBounds j (keptShape m a.shape)) :
    (a.fiber m hm j hj).toArray.size = blockMid a.shape p c := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  rw [size_toArray, shape_fiber, hb, reducedShape_blockMask (by lia)]
  rfl

theorem reduceFold_eq (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFold op init m hm keepdims = a.reduce (·.foldl op init) m hm keepdims := by
  unfold reduceFold
  split
  · rename_i h
    unfold reduce
    simp only [h, ↓reduceIte]
  · rename_i h
    dsimp only
    split
    · rename_i hb
      apply NDArray.ext (by simp)
      intro j h1 h2
      rw [getElem_reduceBlockWith, getElem_reduce, foldl_eq,
        Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _)]
      simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
    · unfold reduce
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext j hj
      rw [foldAffine_eq]
      rfl

theorem reduceFoldFirst_eq (f : α → α → α) (init : α) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFoldFirst f init m hm keepdims = a.reduce (·.foldFirst f init) m hm keepdims := by
  unfold reduceFoldFirst
  split
  · rename_i h
    unfold reduce
    simp only [h, ↓reduceIte]
  · rename_i h
    dsimp only
    split
    · rename_i hb
      split
      · rename_i hn
        apply NDArray.ext (by simp)
        intro j h1 h2
        have hj' : InBounds j (reduceShape m a.shape keepdims) := by simpa using h1
        obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj'
        rw [getElem_reduceBlockWith, getElem_reduce,
          foldFirst_eq_fold _ _ _ (blockMid a.shape (maskBlock m).1 (maskBlock m).2 - 1) ?_]
        rotate_left
        · rw [size_toArray_fiber_block hm hb]; lia
        simp only [Nat.add_comm 1]
        congr 1
        simp only [firstSlices, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
        rw [getElem_toArray_fiber_block a m hm hb]
        simp only [toArray, hdiv, hmod, Nat.add_zero]
      · rename_i hn
        apply NDArray.ext (by simp)
        intro j h1 h2
        rw [getElem_reduceBlockWith, getElem_reduce, foldFirst_eq]
        have he : (a.fiber m hm (reduceKept m keepdims j)
            (inBounds_reduceKept (by simpa using h2))).toList = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [toList, Array.length_toList, size_toArray_fiber_block hm hb]
          lia
        rw [he]
        simp only [Nat.fold_zero, Storage.toArray_ofFn, Array.getElem_ofFn]
    · unfold reduce
      simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `reduceAxesFold` reduces each fiber with a fold of its entries in row-major order. -/
theorem reduceAxesFold_eq (op : β → α → β) (init : β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) :
    a.reduceAxesFold op init axis keepdims = a.reduceAxes (·.foldl op init) axis keepdims := by
  unfold reduceAxesFold reduceAxes
  split
  · rw [reduceFold_eq]
  · rfl

/-- `prod` reduces each fiber with the product of its entries from `1`, in row-major order. -/
theorem prod_eq_reduceAxes [Mul α] [One α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.prod axis keepdims = a.reduceAxes (·.foldl (· * ·) 1) axis keepdims :=
  reduceAxesFold_eq ..

/-! ### Sums

`sum` and `sumMap` sum the fibers in NumPy's order (`sumRuns`): `getElem_sum`, `getElem_sumMap`.
Their code, `sumImpl` and `sumMapImpl`, computes the same arrays: `sum_eq_sumImpl` and
`sumMap_eq_sumMapImpl`, which register it with `@[csimp]`. -/

section Sums

theorem runLengthRev_replicate_false_append : ∀ {d : Nat} {t : Shape} (m : List Bool) (s : Shape),
    t.length = d → runLengthRev (List.replicate d false ++ m) (t ++ s) =
      if Shape.size t = 1 then runLengthRev m s else 1
  | 0, [], m, s, _ => by simp
  | d + 1, x :: t, m, s, h => by
    rw [List.replicate_succ, List.cons_append, List.cons_append, size_cons]
    by_cases hx : x = 1
    · subst hx
      rw [runLengthRev, runLengthRev_replicate_false_append m s (by simpa using h), Nat.one_mul]
    · have : x * Shape.size t ≠ 1 := fun e => hx (Nat.eq_one_of_mul_eq_one_right e)
      simp only [this, ↓reduceIte]
      unfold runLengthRev
      split <;> simp_all
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h

theorem runLengthRev_replicate_true_append : ∀ {c : Nat} {u : Shape} (m : List Bool) (s : Shape),
    u.length = c → runLengthRev (List.replicate c true ++ m) (u ++ s) = Shape.size u * runLengthRev m s
  | 0, [], m, s, _ => by simp
  | c + 1, x :: u, m, s, h => by
    rw [List.replicate_succ, List.cons_append, List.cons_append, runLengthRev,
      runLengthRev_replicate_true_append m s (by simpa using h), size_cons, Nat.mul_assoc]
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h

theorem size_reverse (s : Shape) : Shape.size s.reverse = Shape.size s := List.prod_reverse s

/-- Along a block of axes, NumPy sums the fibers pairwise as one run when the axes after the block
have length `1`, and adds their entries one by one otherwise. -/
theorem runLength_blockMask {p c d : Nat} {s : Shape} (h : p + c + d = s.length) :
    runLength (blockMask p c d) s = if blockInner s p c = 1 then blockMid s p c else 1 := by
  have e : s.reverse = (s.drop (p + c)).reverse ++ (((s.drop p).take c).reverse ++
      (s.take p).reverse) := by
    conv => lhs; rw [eq_append_block s p c]
    simp [List.append_assoc]
  unfold runLength blockMask
  rw [e]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [runLengthRev_replicate_false_append _ _ (by simp; lia),
    runLengthRev_replicate_true_append _ _ (by simp; lia)]
  have hf : runLengthRev (List.replicate p false) (s.take p).reverse = 1 := by
    have := runLengthRev_replicate_false_append (d := p) (t := (s.take p).reverse) [] []
      (by simp; lia)
    simp only [List.append_nil] at this
    rw [this]
    split <;> rfl
  rw [hf, Nat.mul_one, size_reverse, size_reverse]
  rfl

theorem reduceAxesMask_eq (φ : List Bool → NDArray α → β) (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (keepdims : Bool) :
    a.reduceAxesMask φ axis keepdims = a.reduce (φ m) m (length_axisMask h) keepdims := by
  unfold reduceAxesMask
  split
  · rename_i m' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

variable [Add β] [Zero β] [PairwiseSumOps β]

omit [Storage β] [PairwiseSumOps β] [Zero β] [Add β] in
theorem toList_map_eq_rangeList (f : α → β) (x : NDArray α) :
    x.toList.map f = Storage.rangeList f x.buf 0 (Storage.size x.buf) (by lia) :=
  List.ext_getElem (by simp [toList, toArray, Storage.size_eq]) fun i h₁ h₂ => by
    simp [toList, toArray]

/-- Along a block of axes followed by axes of length `1` only, the fiber of an output entry is the
contiguous range of the entries of `a` from its position times the length of the block. -/
theorem rangeList_eq_toList_fiber_block {γ : Type w} (g : α → γ) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) {p c : Nat} (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (j : List Nat) (hj : InBounds j (reduceShape m a.shape keepdims))
    (h : flatIndex (reduceShape m a.shape keepdims) j * blockMid a.shape p c +
      blockMid a.shape p c ≤ Storage.size a.buf) :
    Storage.rangeList g a.buf (flatIndex (reduceShape m a.shape keepdims) j * blockMid a.shape p c)
        (blockMid a.shape p c) h =
      (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).toList.map g := by
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [h1, Nat.div_one] at hdiv
  rw [h1, Nat.mod_one] at hmod
  apply List.ext_getElem (by simp [toList, size_toArray_fiber_block hm hb])
  intro r hr₁ hr₂
  simp only [Storage.getElem_rangeList, List.getElem_map, toList, Array.getElem_toList]
  rw [getElem_toArray_fiber_block a m hm hb]
  simp only [toArray, h1, Nat.mul_one, ← hdiv, ← hmod, Nat.add_zero]

@[simp] theorem shape_reduceRunsBlock (f : α → β)
    (B : Option Nat) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) (h1 : blockInner a.shape p c = 1) :
    (a.reduceRunsBlock f B m hm keepdims p c hb h1).shape = reduceShape m a.shape keepdims := by
  rfl

theorem getElem_reduceRunsBlock (f : α → β) {B : Option Nat}
    (hB : B ≠ some 0) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) (h1 : blockInner a.shape p c = 1)
    (j : List Nat) (hj : InBounds j (a.reduceRunsBlock f B m hm keepdims p c hb h1).shape) :
    (a.reduceRunsBlock f B m hm keepdims p c hb h1)[j] =
      sumRuns (runLength m a.shape) (B.getD (runLength m a.shape))
        ((a.fiber m hm (reduceKept m keepdims j)
          (inBounds_reduceKept (by simpa using hj))).toList.map f) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hrun := runLength_blockMask (s := a.shape) (show p + c + (m.length - p - c) =
    a.shape.length by lia)
  rw [← hb, h1] at hrun
  simp only [↓reduceIte] at hrun
  rw [getElem_eq_toArray]
  simp only [reduceRunsBlock, toArray, Storage.toArray_ofFn, Array.getElem_ofFn]
  rw [Storage.sumRunsRange_eq _ _ (fun hL => by
    cases B with
    | none => simp; lia
    | some b => cases b with
      | zero => exact absurd rfl hB
      | succ b => simp)]
  simp only [hrun]
  rw [rangeList_eq_toList_fiber_block f a m hm keepdims hb h1 j (by simpa using hj)]

/-- `reduceRuns` sums each fiber in NumPy's order. -/
theorem reduceRuns_eq (f : α → β) {B : Option Nat} (hB : B ≠ some 0) (a : NDArray α)
    (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceRuns f B m hm keepdims = a.reduce (fun x =>
      sumRuns (runLength m a.shape) (B.getD (runLength m a.shape)) (x.toList.map f)) m hm
      keepdims := by
  have hpos : ∀ L, 1 < L → 0 < B.getD L := by
    intro L hL
    cases B with
    | none => simp; lia
    | some b => cases b with
      | zero => exact absurd rfl hB
      | succ b => simp
  have hm' : m.length = a.shape.length := hm
  unfold reduceRuns
  dsimp only
  split
  · rename_i hb
    have hl := le_length_of_eq_blockMask hb
    have hrun := runLength_blockMask (s := a.shape) (show (maskBlock m).1 + (maskBlock m).2 +
      (m.length - (maskBlock m).1 - (maskBlock m).2) = a.shape.length by lia)
    rw [← hb] at hrun
    split
    · rename_i h1
      apply NDArray.ext (by simp [reduceRunsBlock])
      intro j hj₁ hj₂
      rw [getElem_reduce, getElem_reduceRunsBlock f hB]
    · rename_i h1
      simp only [h1, ↓reduceIte] at hrun
      apply NDArray.ext (by simp)
      intro j hj₁ hj₂
      rw [getElem_reduceBlockWith, getElem_reduce]
      simp only [hrun, sumRuns, Nat.le_refl, ↓reduceIte, List.foldl_map, toList, Array.foldl_toList]
      rw [Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _)]
      simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
  · rename_i hb
    apply NDArray.ext (by simp)
    intro j hj₁ hj₂
    rw [getElem_reduce, getElem_ofFn, Storage.sumRunsRange_eq _ _ (hpos _),
      toList_map_eq_rangeList]

theorem sum_eq_reduce [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (keepdims : Bool) :
    a.sum axis keepdims = a.reduce (fun x => sumRuns (runLength m a.shape) (runLength m a.shape)
      x.toList) m (length_axisMask h) keepdims := by
  unfold sum
  rw [reduceAxesMask_eq _ a h]

/-- The code of `sum` computes `sum`. -/
@[csimp] theorem sum_eq_sumImpl : @sum = @sumImpl := by
  funext α _ _ _ _ a axis keepdims
  unfold sum sumImpl reduceAxesMask
  split
  · rename_i m h
    rw [reduceRuns_eq id (by simp)]
    simp
  · rfl

theorem sumMap_eq_reduce (f : α → β) (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.sumMap f axis keepdims = a.reduce (fun x => sumRuns (runLength m a.shape) bufferSize
      (x.toList.map f)) m (length_axisMask h) keepdims := by
  unfold sumMap
  rw [reduceAxesMask_eq _ a h]

/-- The code of `sumMap` computes `sumMap`. -/
@[csimp] theorem sumMap_eq_sumMapImpl : @sumMap = @sumMapImpl := by
  funext α β _ _ _ _ _ f a axis keepdims
  unfold sumMap sumMapImpl reduceAxesMask
  split
  · rename_i m h
    rw [reduceRuns_eq f (by simp [bufferSize])]
    rfl
  · rfl

theorem sumMap?_eq (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.sumMap? f axis keepdims = some (a.sumMap f axis keepdims) := by
  unfold sumMap?
  rw [h]

/-- The code of `sumMap?` computes `sumMap?`. -/
@[csimp] theorem sumMap?_eq_sumMapImpl? : @sumMap? = @sumMapImpl? := by
  funext α β _ _ _ _ _ f a axis keepdims
  unfold sumMap? sumMapImpl?
  split
  · rename_i m h
    split
    · rename_i m' h'
      rw [h] at h'
      cases h'
      rw [sumMap_eq_reduce f a h, reduceRuns_eq f (by simp [bufferSize])]
      rfl
    · rename_i h'
      rw [h] at h'
      cases h'
  · rename_i h
    split
    · rename_i m' h'
      rw [h] at h'
      cases h'
    · rfl

/-- `sumMap?` succeeds exactly when the axes are valid. -/
theorem isSome_sumMap? (f : α → β) (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.sumMap? f axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold sumMap?
  split <;> simp_all

/-- The shape of `sumMap`: that of the reduction along the axes. -/
theorem shape_sumMap (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.sumMap f axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [sumMap_eq_reduce f a h, shape_reduce]

/-- The entry of `sumMap f` at `j`: NumPy's sum with a cast of the entries of the fiber of `j`
converted by `f`: the runs of `runLength m a.shape` entries are cut into pieces of `bufferSize`
entries, summed pairwise, and the sums are added in order to `0`. -/
theorem getElem_sumMap (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.sumMap f axis keepdims).shape) :
    (a.sumMap f axis keepdims)[j] = sumRuns (runLength m a.shape) bufferSize
      ((a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_sumMap f a h keepdims ▸ hj))).toList.map f) := by
  rw [getElem_of_eq (sumMap_eq_reduce f a h keepdims), getElem_reduce]

end Sums

/-- The shape of `sum`: that of the reduction along the axes. -/
theorem shape_sum [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.sum axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [sum_eq_reduce a h, shape_reduce]

/-- The entry of `sum` at `j`: NumPy's sum of the entries of the fiber of `j`. The runs of
`runLength m a.shape` consecutive entries are summed pairwise (`pairwiseSum`), and the sums added in
order to `0`; when `runLength m a.shape ≤ 1`, the entries are added one by one, from `0`. -/
theorem getElem_sum [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.sum axis keepdims).shape) :
    (a.sum axis keepdims)[j] = sumRuns (runLength m a.shape) (runLength m a.shape)
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_sum a h keepdims ▸ hj))).toList := by
  rw [getElem_of_eq (sum_eq_reduce a h keepdims), getElem_reduce]

theorem sum?_eq [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.sum? axis keepdims = some (a.sum axis keepdims) := by
  unfold sum?
  rw [h]

/-- The code of `sum?` computes `sum?`. -/
@[csimp] theorem sum?_eq_sumImpl? : @sum? = @sumImpl? := by
  funext α _ _ _ _ a axis keepdims
  unfold sum? sumImpl?
  split
  · rename_i m h
    split
    · rename_i m' h'
      rw [h] at h'
      cases h'
      rw [sum_eq_reduce a h, reduceRuns_eq id (by simp)]
      simp
    · rename_i h'
      rw [h] at h'
      cases h'
  · rename_i h
    split
    · rename_i m' h'
      rw [h] at h'
      cases h'
    · rfl

/-- `sum?` succeeds exactly when the axes are valid. -/
theorem isSome_sum? [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : (a.sum? axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold sum?
  split <;> simp_all

/-- For an associative and commutative addition with identity `0`, from which the pairwise sums
start, `sum` reduces each fiber with the sum of its entries from `0`, in row-major order. -/
theorem sum_eq_reduceAxes_foldl [Add α] [Zero α] [PairwiseSumOps α]
    (hassoc : ∀ a b c : α, a + b + c = a + (b + c)) (hcomm : ∀ a b : α, a + b = b + a)
    (hzero : ∀ a : α, 0 + a = a) (hstart : (PairwiseSumOps.start : α) = 0) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.sum axis keepdims = a.reduceAxes (·.foldl (· + ·) 0) axis keepdims := by
  unfold sum reduceAxesMask reduceAxes
  split
  · congr 1
    funext x
    dsimp only
    rw [sumRuns_eq_foldl hassoc hcomm hzero hstart, foldl_eq, Array.foldl_toList]
    rfl
  · rfl


/-! ### Sums and products in another type -/

section Map

variable {γ : Type w} [Storage γ]

/-- The fibers of `a.map f` are the fibers of `a`, mapped by `f`. -/
theorem fiber_map (f : α → β) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) :
    (a.map f).fiber m hm j hj = (a.fiber m hm j hj).map f := by
  have hm' : m.length = (a.map f).ndim := hm
  have hj' : InBounds j (keptShape m (a.map f).shape) := hj
  show (a.map f).fiber m hm' j hj' = _
  apply NDArray.ext (by simp)
  intro k h1 h2
  simp only [getElem_fiber, getElem_map]
  exact congrArg f (getElem_fiber a m hm j hj k (by simpa using h2)).symm

/-- A reduction of `a.map f` is a reduction of `a`, whose fibers are mapped by `f`. -/
theorem reduce_map (φ : NDArray β → γ) (f : α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.map f).reduce φ m hm keepdims = a.reduce (fun x => φ (x.map f)) m hm keepdims := by
  unfold reduce
  split
  · rfl
  · congr 1
    funext j hj
    exact congrArg φ (fiber_map f a m hm _ _)

theorem reduceAxes_map (φ : NDArray β → γ) (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.map f).reduceAxes φ axis keepdims = a.reduceAxes (fun x => φ (x.map f)) axis keepdims := by
  unfold reduceAxes
  split
  · rename_i m h
    split
    · rename_i m' h'
      have : m = m' := Option.some.inj (h.symm.trans h')
      subst this
      exact reduce_map φ f a m _ keepdims
    · rename_i h'
      exact absurd (h.symm.trans h') (by simp)
  · rename_i h
    split
    · rename_i m' h'
      exact absurd (h.symm.trans h') (by simp)
    · rfl

theorem foldl_map {δ : Type w} (op : δ → β → δ) (init : δ) (f : α → β) (a : NDArray α) :
    (a.map f).foldl op init = a.foldl (fun acc x => op acc (f x)) init := by
  rw [foldl_eq, foldl_eq, toArray_map, Array.foldl_map]

/-- `reduceAxesFoldMap?` succeeds when the axes are valid, with the reduction of `a.map f`. -/
theorem reduceAxesFoldMap?_eq (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (keepdims : Bool) :
    a.reduceAxesFoldMap? op init f axis keepdims =
      some ((a.map f).reduceAxes (·.foldl op init) axis keepdims) := by
  unfold reduceAxesFoldMap?
  split
  · rename_i m' h'
    rw [reduceFold_eq, reduceAxes_map, reduceAxes_eq _ a h']
    simp only [foldl_map]
  · rename_i h'
    exact absurd (h.symm.trans h') (by simp)

/-- `reduceAxesFoldMap?` succeeds exactly when the axes are valid. -/
theorem isSome_reduceAxesFoldMap? (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.reduceAxesFoldMap? op init f axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold reduceAxesFoldMap?
  split <;> simp_all

theorem prodMap_eq_reduceAxes [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.prodMap f axis keepdims = a.reduceAxes (·.foldl (fun acc x => acc * f x) 1) axis keepdims :=
  reduceAxesFold_eq ..

/-- `prodMap f` is the product of the entries converted by `f`. -/
theorem prodMap_eq_prod_map [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.prodMap f axis keepdims = (a.map f).prod axis keepdims := by
  rw [prodMap_eq_reduceAxes, prod_eq_reduceAxes, reduceAxes_map]
  simp only [foldl_map]

theorem prodMap?_eq [Mul β] [One β] (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.prodMap? f axis keepdims = some (a.prodMap f axis keepdims) := by
  unfold prodMap? prodMap reduceAxesFold reduceAxesFoldMap?
  split
  · rfl
  · rename_i h'
    exact absurd (h.symm.trans h') (by simp)

/-- `prodMap?` succeeds exactly when the axes are valid. -/
theorem isSome_prodMap? [Mul β] [One β] (f : α → β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : (a.prodMap? f axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold prodMap? reduceAxesFoldMap?
  split <;> simp_all

/-- The shape of `prodMap`: that of the reduction along the axes. -/
theorem shape_prodMap [Mul β] [One β] (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.prodMap f axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [prodMap_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `prodMap f` at `j`: the product of the entries of the fiber of `j` converted by
`f`, from `1` in row-major order. -/
theorem getElem_prodMap [Mul β] [One β] (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.prodMap f axis keepdims).shape) :
    (a.prodMap f axis keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_prodMap f a h keepdims ▸ hj))).toList.foldl
        (fun acc x => acc * f x) 1 := by
  rw [getElem_of_eq (prodMap_eq_reduceAxes f a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rfl

/-- `sumMap f` is the sum of the entries converted by `f` when NumPy's buffer holds the runs whole
(`runLength m a.shape ≤ bufferSize`). -/
theorem sumMap_eq_sum_map [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (hL : runLength m a.shape ≤ bufferSize) (keepdims : Bool) :
    a.sumMap f axis keepdims = (a.map f).sum axis keepdims := by
  have h' : axisMask (a.map f).ndim axis = some m := h
  apply NDArray.ext (by rw [shape_sumMap f a h, shape_sum (a.map f) h', shape_map])
  intro j h1 h2
  rw [getElem_sumMap f a h, getElem_sum (a.map f) h']
  simp only [shape_map]
  have hx : ∀ x : NDArray α, (x.map f).toList = x.toList.map f := by
    intro x; simp [toList, toArray_map]
  erw [fiber_map f a m (length_axisMask h)]
  rw [hx]
  generalize List.map f _ = l
  unfold sumRuns
  split
  · rfl
  · rename_i hL'
    have e : (chunks (runLength m a.shape) l).flatMap (chunks bufferSize) =
        (chunks (runLength m a.shape) l).flatMap (chunks (runLength m a.shape)) := by
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro c hc
      have := length_le_of_mem_chunks (by lia) hc
      by_cases hc' : c = []
      · subst hc'; simp
      · rw [chunks_of_length_le hc' (by lia), chunks_of_length_le hc' (by lia)]
    rw [e]

end Map

/-- `all` reduces each fiber with `&&` from `true`. -/
theorem all_eq_reduceAxes (a : NDArray Bool) (axis : Option (List Int)) (keepdims : Bool) :
    a.all axis keepdims = a.reduceAxes (·.foldl (· && ·) true) axis keepdims :=
  reduceAxesFold_eq ..

/-- `any` reduces each fiber with `||` from `false`. -/
theorem any_eq_reduceAxes (a : NDArray Bool) (axis : Option (List Int)) (keepdims : Bool) :
    a.any axis keepdims = a.reduceAxes (·.foldl (· || ·) false) axis keepdims :=
  reduceAxesFold_eq ..

/-- The shape of `prod`: that of the reduction along the axes. -/
theorem shape_prod [Mul α] [One α] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.prod axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [prod_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `prod` at `j`: the product of the entries of the fiber of `j`, from `1` in
row-major order. -/
theorem getElem_prod [Mul α] [One α] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.prod axis keepdims).shape) :
    (a.prod axis keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_prod a h keepdims ▸ hj))).toList.foldl (· * ·) 1 := by
  rw [getElem_of_eq (prod_eq_reduceAxes a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rfl

/-- The shape of `all`: that of the reduction along the axes. -/
theorem shape_all (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.all axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [all_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `all` at `j` is true exactly when all the entries of the fiber of `j` are true. -/
theorem getElem_all (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.all axis keepdims).shape) :
    (a.all axis keepdims)[j] = (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_all a h keepdims ▸ hj))).toList.all id := by
  rw [getElem_of_eq (all_eq_reduceAxes a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rw [List.foldl_and_eq_and_all, Bool.true_and]
  rfl

/-- The shape of `any`: that of the reduction along the axes. -/
theorem shape_any (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.any axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [any_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `any` at `j` is true exactly when some entry of the fiber of `j` is true. -/
theorem getElem_any (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.any axis keepdims).shape) :
    (a.any axis keepdims)[j] = (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_any a h keepdims ▸ hj))).toList.any id := by
  rw [getElem_of_eq (any_eq_reduceAxes a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rw [List.foldl_or_eq_or_any, Bool.false_or]
  rfl

end NDArray

end Numeric
