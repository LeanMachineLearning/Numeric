/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.Storage.Reduce
import all Numeric.Storage.Reduce
public import Numeric.Properties.Storage

/-!
# Properties of `Numeric.Storage.Reduce`

* `Storage.toArray_reduceBlock`: the entry `q = o * inner + i` of `Storage.reduceBlock` is the fold
  of `op q`, from the entry `q` of the output buffer, over the entries `i` of the slices
  `r0, …, r0 + cnt - 1` of block `o`.
* `Storage.toArray_scanBlock`: `Storage.scanBlock` folds the columns of the blocks of rows
  (`Storage.scanEntry`).
* `Storage.foldFirstUntilRange_eq`: `Storage.foldFirstUntilRange` is `foldFirstList` of the range,
  when the entries it skips and the values where it stops leave the running value unchanged
  (`Storage.foldUntilLoop_eq_uloop`, with `Storage.eq_skipRun` and `Storage.skipRun_found`).
* `Storage.argRange_eq`: `Storage.argRange` is `argBestList` of the range
  (`Storage.argUntilLoop_eq_argLoop`), and
  `Storage.argStride_eq`: `Storage.argStride` is `argBestList` of the entries at the positions
  `lo, lo + s, …`.
-/

public section

universe u v w

namespace Numeric

/-! ### Reductions -/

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

/-! ### Kernels of the cumulative folds -/

namespace Storage

variable {α : Type u} [Storage α]

theorem shiftLoop_eq_fold {N : Nat} (f : α → α → α) (hN : N < USize.size) (qEnd : USize)
    (hqEnd : qEnd.toNat ≤ N) :
    ∀ (k : Nat) (q p : USize) (hp : p.toNat + (qEnd.toNat - q.toNat) ≤ N)
      (out : {c : Buf α // size c = N}) (hk : q.toNat + k = qEnd.toNat),
      shiftLoop f hN qEnd hqEnd q p hp out =
        Nat.fold k (fun i _ out => shiftStep f (q.toNat + i) (p.toNat + i) (by lia) (by lia) out) out
  | 0, q, p, hp, out, hk => by
    rw [shiftLoop]
    have h : ¬ q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, Nat.fold_zero]
  | k + 1, q, p, hp, out, hk => by
    rw [shiftLoop]
    have h : q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hq1 : (q + 1).toNat = q.toNat + 1 := USize.toNat_add_one_of_lt (by lia)
    have hp1 : (p + 1).toNat = p.toNat + 1 := USize.toNat_add_one_of_lt (by lia)
    simp only [h, ↓reduceDIte]
    rw [shiftLoop_eq_fold f hN qEnd hqEnd k (q + 1) (p + 1) _ _ (by lia),
      Nat.fold_congr (Nat.add_comm k 1), Nat.fold_add]
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    congr 1
    funext i hi out
    congr 1 <;> lia

theorem scanLoop_eq_fold {N : Nat} (f : α → α → α) (hN : N < USize.size) (qEnd : USize)
    (hqEnd : qEnd.toNat ≤ N) :
    ∀ (k : Nat) (q : USize) (acc : α) (out : {c : Buf α // size c = N})
      (hk : q.toNat + k = qEnd.toNat) (hq1 : 1 ≤ q.toNat)
      (_ : acc = (toArray out.1)[q.toNat - 1]'(by rw [← size_eq, out.2]; lia)),
      scanLoop f hN qEnd hqEnd q acc out =
        Nat.fold k (fun i _ out => shiftStep f (q.toNat + i) (q.toNat - 1 + i) (by lia) (by lia) out)
          out
  | 0, q, acc, out, hk, _, _ => by
    rw [scanLoop]
    have h : ¬ q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, Nat.fold_zero]
  | k + 1, q, acc, out, hk, hq1, hacc => by
    rw [scanLoop]
    have h : q < qEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hq1' : (q + 1).toNat = q.toNat + 1 := USize.toNat_add_one_of_lt (by lia)
    simp only [h, ↓reduceDIte]
    rw [scanLoop_eq_fold f hN qEnd hqEnd k (q + 1) _ _ (by lia) (by lia) (by
        simp only [toArray_set, get_eq', hq1', Nat.add_sub_cancel, Array.getElem_set_self]),
      Nat.fold_congr (Nat.add_comm k 1), Nat.fold_add]
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    have e : (⟨set out.1 q.toNat (f acc (get out.1 q.toNat (by rw [out.2]; lia)))
        (by rw [out.2]; lia), by rw [size_set, out.2]⟩ : {c : Buf α // size c = N}) =
        shiftStep f q.toNat (q.toNat - 1) (by lia) (by lia) out := by
      unfold shiftStep
      congr 2
      rw [hacc, get_eq', get_eq']
    congr 1
    funext i hi out
    congr 1 <;> lia

theorem shiftRange_eq_fold {N : Nat} (f : α → α → α) (qb pb len : Nat) (hq : qb + len ≤ N)
    (hp : pb + len ≤ N) (out : {c : Buf α // size c = N}) :
    shiftRange f qb pb len hq hp out =
      Nat.fold len (fun i _ out => shiftStep f (qb + i) (pb + i) (by lia) (by lia) out) out := by
  unfold shiftRange
  split
  · rename_i hN
    have hq' : qb.toUSize.toNat = qb := USize.toNat_ofNat_of_lt' (by lia)
    have hp' : pb.toUSize.toNat = pb := USize.toNat_ofNat_of_lt' (by lia)
    split
    · rename_i hs
      rw [scanLoop_eq_fold _ _ _ _ len _ _ _ (by rw [hq', USize.toNat_ofNat_of_lt' (by lia)])
        (by rw [hq']; lia) (by simp only [get_eq', hq']; congr 1; lia)]
      congr 1
      funext i hi out
      congr 1 <;> simp only [hq'] <;> lia
    · rw [shiftLoop_eq_fold _ _ _ _ len _ _ _ _ (by rw [hq', USize.toNat_ofNat_of_lt' (by lia)])]
      congr 1
      funext i hi out
      congr 1 <;> simp [hq', hp']
  · rfl

/-- The entry at position `q` of `scanBlock` applied to a buffer with entries `X`, viewed as
`outer` blocks of `L` rows of `inner` entries: in the rows `t ≥ tStart` of each block, the fold of
`f` down its column from row `tStart - 1` (`toArray_scanBlock`). -/
def scanEntry (f : α → α → α) (outer L inner tStart : Nat) (X : Array α)
    (hX : X.size = outer * L * inner) (q : Nat) (hq : q < outer * L * inner) : α :=
  if h : q / inner % L < tStart then X[q]
  else Nat.fold (q / inner % L + 1 - tStart) (fun u _ acc => f acc (X[(q / inner / L * L +
      (tStart + u)) * inner + q % inner]'(by
        rw [hX]; exact Nat.mul_add_mul_add_lt_mul_mul (Nat.div_div_lt_of_lt_mul_mul hq)
          (by have := Nat.div_mod_lt_of_lt_mul_mul hq; lia) (Nat.mod_lt_of_lt_mul hq))))
    (X[(q / inner / L * L + (tStart - 1)) * inner + q % inner]'(by
        rw [hX]; exact Nat.mul_add_mul_add_lt_mul_mul (Nat.div_div_lt_of_lt_mul_mul hq)
          (by have := Nat.div_mod_lt_of_lt_mul_mul hq; lia) (Nat.mod_lt_of_lt_mul hq)))

theorem eq_block (q L inner : Nat) :
    q = (q / inner / L * L + q / inner % L) * inner + q % inner := by
  rw [Nat.mul_comm (q / inner / L), Nat.div_add_mod, Nat.mul_comm, Nat.div_add_mod]

omit [Storage α] in
/-- `scanEntry` at the position of entry `i` of row `t` of block `o`. -/
theorem scanEntry_mk (f : α → α → α) (outer L inner tStart : Nat) (X : Array α)
    (hX : X.size = outer * L * inner) {o t i : Nat} (ho : o < outer) (ht : t < L) (hi : i < inner) :
    scanEntry f outer L inner tStart X hX ((o * L + t) * inner + i) (Nat.mul_add_mul_add_lt_mul_mul ho ht hi) =
      if h : t < tStart then X[(o * L + t) * inner + i]'(by rw [hX]; exact Nat.mul_add_mul_add_lt_mul_mul ho ht hi)
      else Nat.fold (t + 1 - tStart) (fun u _ acc => f acc (X[(o * L + (tStart + u)) * inner + i]'(by
          rw [hX]; exact Nat.mul_add_mul_add_lt_mul_mul ho (by lia) hi)))
        (X[(o * L + (tStart - 1)) * inner + i]'(by rw [hX]; exact Nat.mul_add_mul_add_lt_mul_mul ho (by lia) hi)) := by
  have h1 : ((o * L + t) * inner + i) / inner = o * L + t := Nat.mul_add_div_of_lt hi
  have h2 : ((o * L + t) * inner + i) % inner = i := Nat.mul_add_mod_of_lt hi
  have h3 : (o * L + t) / L = o := Nat.mul_add_div_of_lt ht
  have h4 : (o * L + t) % L = t := Nat.mul_add_mod_of_lt ht
  unfold scanEntry
  have e : ((o * L + t) * inner + i) / inner % L = t := by rw [h1, h4]
  split
  · rename_i h
    rw [e] at h
    simp only [h, ↓reduceDIte]
  · rename_i h
    rw [e] at h
    simp only [h, ↓reduceDIte]
    rw [Nat.fold_congr (show ((o * L + t) * inner + i) / inner % L + 1 - tStart = t + 1 - tStart by
      rw [e])]
    simp only [h1, h2, h3]

omit [Storage α] in
/-- The recursion of `scanEntry`: in a row `t ≥ tStart`, the entry is `f` of the entry above it and
the entry of `X`. -/
theorem scanEntry_step (f : α → α → α) (outer L inner tStart : Nat) (htS : 1 ≤ tStart)
    (X : Array α) (hX : X.size = outer * L * inner) {q : Nat} (hq : q < outer * L * inner)
    (ht : tStart ≤ q / inner % L) :
    scanEntry f outer L inner tStart X hX q hq =
      f (scanEntry f outer L inner tStart X hX (q - inner) (by lia))
        (X[q]'(by rw [hX]; exact hq)) := by
  have ho := Nat.div_div_lt_of_lt_mul_mul hq
  have htL := Nat.div_mod_lt_of_lt_mul_mul hq
  have hi : q % inner < inner := Nat.mod_lt_of_lt_mul hq
  have hq' := eq_block q L inner
  generalize q / inner / L = o at ho hq' ht htL
  generalize q / inner % L = t at ho hq' ht htL
  generalize q % inner = i at ho hq' ht htL hi
  subst hq'
  have e : (o * L + t) * inner + i - inner = (o * L + (t - 1)) * inner + i := by
    have : (o * L + t) * inner = (o * L + (t - 1)) * inner + inner := by
      rw [← Nat.succ_mul]; congr 1; lia
    lia
  have hX' : ∀ {x y : Nat} (hxy : x = y) (hx : x < X.size), X[x] = X[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  rw [scanEntry_mk f outer L inner tStart X hX ho htL hi]
  have hsub : scanEntry f outer L inner tStart X hX ((o * L + t) * inner + i - inner) (by lia) =
      scanEntry f outer L inner tStart X hX ((o * L + (t - 1)) * inner + i)
        (Nat.mul_add_mul_add_lt_mul_mul ho (by lia) hi) := by
    congr 1
  rw [hsub, scanEntry_mk f outer L inner tStart X hX ho (by lia) hi]
  simp only [show ¬ t < tStart by lia, ↓reduceDIte]
  by_cases h : t - 1 < tStart
  · simp only [h, ↓reduceDIte]
    have : t + 1 - tStart = 0 + 1 := by lia
    rw [Nat.fold_congr this, Nat.fold_succ, Nat.fold_zero]
    congr 1
    · exact hX' (by congr 2; lia) _
    · exact hX' (by congr 2; lia) _
  · simp only [h, ↓reduceDIte]
    have : t + 1 - tStart = (t - 1 + 1 - tStart) + 1 := by lia
    rw [Nat.fold_congr this, Nat.fold_succ]
    congr 1
    exact hX' (by congr 2; lia) _

/-- The state of `scanBlock` after the positions below `cur`. -/
theorem toArray_shiftStep_scan (f : α → α → α) (outer L inner tStart : Nat) (htS : 1 ≤ tStart)
    (out : {c : Buf α // size c = outer * L * inner}) (X : Array α)
    (hX : X.size = outer * L * inner) (cur : Nat)
    (hcur : toArray out.1 = Array.ofFn fun q : Fin (outer * L * inner) =>
      if q.1 < cur then scanEntry f outer L inner tStart X hX q q.2 else X[q]'(by rw [hX]; exact q.2))
    (q p : Nat) (hq : q < outer * L * inner) (hp : p < outer * L * inner) (hpq : p + inner = q)
    (hqc : q = cur) (ht : tStart ≤ q / inner % L) :
    toArray (shiftStep f q p hq hp out).1 = Array.ofFn fun x : Fin (outer * L * inner) =>
      if x.1 < cur + 1 then scanEntry f outer L inner tStart X hX x x.2
      else X[x]'(by rw [hX]; exact x.2) := by
  subst hqc
  apply Array.ext (by simp [shiftStep, hcur])
  intro x h₁ h₂
  simp only [shiftStep, toArray_set, get_eq', Array.getElem_set, hcur, Array.getElem_ofFn]
  split
  · rename_i hx
    subst hx
    simp only [Nat.lt_add_one, ↓reduceIte, Nat.lt_irrefl, show p < q by lia]
    rw [scanEntry_step f outer L inner tStart htS X hX hq ht]
    congr 1
    congr 1
    lia
  · rename_i hx
    have : (x < q + 1) ↔ (x < q) := by lia
    simp only [this]

theorem toArray_fold_shiftStep_scan (f : α → α → α) (outer L inner tStart : Nat) (htS : 1 ≤ tStart)
    (X : Array α) (hX : X.size = outer * L * inner) (qb pb : Nat) (hpq : pb + inner = qb)
    (out : {c : Buf α // size c = outer * L * inner})
    (hcur : toArray out.1 = Array.ofFn fun q : Fin (outer * L * inner) =>
      if q.1 < qb then scanEntry f outer L inner tStart X hX q q.2 else X[q]'(by rw [hX]; exact q.2)) :
    ∀ (len : Nat) (hq : qb + len ≤ outer * L * inner) (_ : pb + len ≤ outer * L * inner)
      (_ : ∀ i, i < len → tStart ≤ (qb + i) / inner % L),
    toArray (Nat.fold len (fun i _ out => shiftStep f (qb + i) (pb + i) (by lia) (by lia) out)
      out).1 = Array.ofFn fun x : Fin (outer * L * inner) =>
        if x.1 < qb + len then scanEntry f outer L inner tStart X hX x x.2
        else X[x]'(by rw [hX]; exact x.2)
  | 0, _, _, _ => by simpa using hcur
  | len + 1, hq, hp, htq => by
    rw [Nat.fold_succ]
    exact toArray_shiftStep_scan f outer L inner tStart htS _ X hX (qb + len)
      (toArray_fold_shiftStep_scan f outer L inner tStart htS X hX qb pb hpq out hcur len
        (by lia) (by lia) (fun i hi => htq i (by lia))) _ _ _ _ (by lia) rfl (htq len (by lia))

omit [Storage α] in
theorem toArray_skip_scan (f : α → α → α) (outer L inner tStart : Nat) (X : Array α)
    (hX : X.size = outer * L * inner) (o s : Nat) (hs : s ≤ L) (hst : s ≤ tStart) :
    (Array.ofFn fun q : Fin (outer * L * inner) =>
      if q.1 < o * L * inner then scanEntry f outer L inner tStart X hX q q.2
      else X[q]'(by rw [hX]; exact q.2)) =
    Array.ofFn fun q : Fin (outer * L * inner) =>
      if q.1 < (o * L + s) * inner then scanEntry f outer L inner tStart X hX q q.2
      else X[q]'(by rw [hX]; exact q.2) := by
  congr 1
  funext q
  by_cases h1 : q.1 < o * L * inner
  · have h2 : q.1 < (o * L + s) * inner :=
      Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by lia))
    simp only [h1, h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    split
    · rename_i h2
      have hinner : 0 < inner := by
        rcases Nat.eq_zero_or_pos inner with h | h
        · subst h; simp at h2
        · exact h
      -- the row of `q` in its block is below `s`
      have hlo : o * L ≤ q.1 / inner := (Nat.le_div_iff_mul_le hinner).2 (by lia)
      have hhi : q.1 / inner < o * L + s := (Nat.div_lt_iff_lt_mul hinner).2 h2
      have hmod : q.1 / inner % L = q.1 / inner - o * L := by
        generalize q.1 / inner = d at hlo hhi ⊢
        obtain ⟨r, rfl⟩ : ∃ r, d = o * L + r := ⟨d - o * L, by lia⟩
        rw [Nat.mul_add_mod_of_lt (by lia)]
        lia
      unfold scanEntry
      split
      · rfl
      · exfalso; lia
    · rfl

theorem toArray_fold_scanBlockStep (f : α → α → α) (outer L inner tStart : Nat) (htS : 1 ≤ tStart)
    (out : Buf α) (hout : size out = outer * L * inner) :
    ∀ (k : Nat) (hk : k ≤ outer),
    toArray (Nat.fold k (fun o ho => scanBlockStep f outer L inner tStart o (by lia))
      (⟨out, hout⟩ : {c : Buf α // size c = outer * L * inner})).1 =
      Array.ofFn fun q : Fin (outer * L * inner) =>
        if q.1 < k * L * inner then
          scanEntry f outer L inner tStart (toArray out) (by rw [← size_eq, hout]) q q.2
        else (toArray out)[q]'(by rw [← size_eq, hout]; exact q.2)
  | 0, _ => by
    rw [Nat.fold_zero]
    apply Array.ext (by simp [← size_eq, hout])
    intro i h₁ h₂
    simp
  | k + 1, hk => by
    rw [Nat.fold_succ]
    have ih := toArray_fold_scanBlockStep f outer L inner tStart htS out hout k (by lia)
    generalize Nat.fold k _ _ = c at ih
    unfold scanBlockStep
    split
    · rename_i h
      rw [toArray_skip_scan f outer L inner tStart _ _ k tStart (by lia) (Nat.le_refl _)] at ih
      rw [shiftRange_eq_fold, toArray_fold_shiftStep_scan f outer L inner tStart htS _ _
        ((k * L + tStart) * inner) ((k * L + (tStart - 1)) * inner) (by
          rw [← Nat.succ_mul]; congr 1; lia) c ih _ (Nat.mul_add_mul_add_mul_le_mul_mul (by lia) (by lia))
          (Nat.mul_add_mul_add_mul_le_mul_mul (by lia) (by lia)) ?_]
      · congr 1
        funext q
        have e : (k * L + tStart) * inner + (L - tStart) * inner = (k + 1) * L * inner := by
          rw [← Nat.add_mul, Nat.succ_mul]; congr 1; lia
        rw [e]
      · intro i hi
        have hinner : 0 < inner := by
          rcases Nat.eq_zero_or_pos inner with h0 | h0
          · subst h0; simp at hi
          · exact h0
        have hd : i / inner < L - tStart := (Nat.div_lt_iff_lt_mul hinner).2 hi
        rw [Nat.mul_comm (k * L + tStart), Nat.mul_add_div hinner,
          show k * L + tStart + i / inner = k * L + (tStart + i / inner) by lia,
          Nat.mul_add_mod_of_lt (by lia)]
        lia
    · rename_i h
      rw [toArray_skip_scan f outer L inner tStart _ _ k L (Nat.le_refl _) (by lia)] at ih
      rw [ih]
      congr 1
      funext q
      rw [Nat.succ_mul, Nat.add_mul]

theorem toArray_scanBlock (f : α → α → α) (outer L inner tStart : Nat) (htS : 1 ≤ tStart)
    (out : Buf α) (hout : size out = outer * L * inner) :
    toArray (scanBlock f outer L inner tStart htS out hout) =
      Array.ofFn fun q : Fin (outer * L * inner) =>
        scanEntry f outer L inner tStart (toArray out) (by rw [← size_eq, hout]) q q.2 := by
  unfold scanBlock
  rw [ufold_eq_fold, toArray_fold_scanBlockStep f outer L inner tStart htS out hout outer
    (Nat.le_refl _)]
  congr 1
  funext q
  simp only [q.2, ↓reduceIte]

/-! ### Runs of entries -/

/-- A function of the positions that takes the same value at an entry that `skip` accepts and at
the next position takes the same value at `skipRun1`. -/
theorem eq_skipRun1 {γ : Sort w} (G : USize → γ) (skip : α → Bool) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b)
    (hG : ∀ p q : USize, (hp : p.toNat < pEnd.toNat) → q.toNat = p.toNat + 1 →
      skip (get b p.toNat (by lia)) = true → G p = G q) :
    ∀ (k : Nat) (p : USize), p.toNat + k = pEnd.toNat → G (skipRun1 skip b pEnd hEnd p) = G p
  | 0, p, hk => by
    rw [skipRun1]
    have h : ¬ p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
  | k + 1, p, hk => by
    rw [skipRun1]
    have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hp1 : (p + 1).toNat = p.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    split
    · rename_i hs
      rw [eq_skipRun1 G skip b pEnd hEnd hG k (p + 1) (by lia),
        hG p (p + 1) (by lia) hp1 (by rwa [uget_eq] at hs)]
    · rfl

/-- The entry at `skipRun1`, if it is below `pEnd`, is rejected by `skip`. -/
theorem skipRun1_found (skip : α → Bool) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b) :
    ∀ (k : Nat) (p : USize), p.toNat + k = pEnd.toNat → ∀ (i : Nat) (hi : i < size b),
      (skipRun1 skip b pEnd hEnd p).toNat = i → i < pEnd.toNat → skip (get b i hi) = false
  | 0, p, hk, i, hi, hq, hlt => by
    rw [skipRun1] at hq
    have h : ¬ p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte] at hq
    lia
  | k + 1, p, hk, i, hi, hq, hlt => by
    rw [skipRun1] at hq
    have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hp1 : (p + 1).toNat = p.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte] at hq
    split at hq
    · exact skipRun1_found skip b pEnd hEnd k (p + 1) (by lia) i hi hq hlt
    · rename_i hs
      subst hq
      rw [uget_eq] at hs
      simpa using hs

/-- A function of the positions that takes the same value at an entry that `skip` accepts and at
the next position takes the same value at `skipRun`. -/
theorem eq_skipRun {γ : Sort w} (G : USize → γ) (skip : α → Bool) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b)
    (hG : ∀ p q : USize, (hp : p.toNat < pEnd.toNat) → q.toNat = p.toNat + 1 →
      skip (get b p.toNat (by lia)) = true → G p = G q) :
    ∀ (k : Nat) (p : USize) (hp : p.toNat ≤ pEnd.toNat), p.toNat + k = pEnd.toNat →
      G (skipRun skip b pEnd hEnd p hp) = G p := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro p hp hk
    rw [skipRun]
    split
    · rename_i h
      have h' := USize.le_iff_toNat_le.1 h
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 hp)] at h'
      simp only [USize.reduceToNat] at h'
      have := pEnd.toNat_lt_size
      have e : ∀ c : USize, c.toNat ≤ 4 → (p + c).toNat = p.toNat + c.toNat := fun c hc => by
        rw [USize.toNat_add_of_lt (by lia)]
      have e1 := e 1 (by simp)
      have e2 := e 2 (by simp)
      have e3 := e 3 (by simp)
      have e4 := e 4 (by simp)
      simp only [USize.reduceToNat] at e1 e2 e3 e4
      dsimp only
      split
      · rename_i hs
        simp only [strictAnd, Bool.and_eq_true, uget_eq] at hs
        obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hs
        rw [ih (k - 4) (by lia) (p + 4) (by rw [e4]; lia) (by rw [e4]; lia),
          hG p (p + 1) (by lia) e1 h0,
          hG (p + 1) (p + 2) (by rw [e1]; lia) (by rw [e1, e2]) (by simpa only [e1] using h1),
          hG (p + 2) (p + 3) (by rw [e2]; lia) (by rw [e2, e3]) (by simpa only [e2] using h2),
          hG (p + 3) (p + 4) (by rw [e3]; lia) (by rw [e3, e4]) (by simpa only [e3] using h3)]
      · exact eq_skipRun1 G skip b pEnd hEnd hG k p hk
    · exact eq_skipRun1 G skip b pEnd hEnd hG k p hk

/-- The entry at `skipRun`, if it is below `pEnd`, is rejected by `skip`. -/
theorem skipRun_found (skip : α → Bool) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b) :
    ∀ (k : Nat) (p : USize) (hp : p.toNat ≤ pEnd.toNat), p.toNat + k = pEnd.toNat →
      ∀ (i : Nat) (hi : i < size b), (skipRun skip b pEnd hEnd p hp).toNat = i → i < pEnd.toNat →
        skip (get b i hi) = false := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro p hp hk i hi hq hlt
    rw [skipRun] at hq
    split at hq
    · rename_i h
      have h' := USize.le_iff_toNat_le.1 h
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 hp)] at h'
      simp only [USize.reduceToNat] at h'
      have := pEnd.toNat_lt_size
      have e4 : (p + 4).toNat = p.toNat + 4 := by
        rw [USize.toNat_add_of_lt (by simp only [USize.reduceToNat]; lia)]
        simp only [USize.reduceToNat]
      dsimp only at hq
      split at hq
      · exact ih (k - 4) (by lia) (p + 4) (by rw [e4]; lia) (by rw [e4]; lia) i hi hq hlt
      · exact skipRun1_found skip b pEnd hEnd k p hk i hi hq hlt
    · exact skipRun1_found skip b pEnd hEnd k p hk i hi hq hlt

/-! ### Folds with runs of unchanged entries -/

/-- `uloop` from a value that no step changes returns it. -/
theorem uloop_eq_self {β : Type v} (n : Nat) (nU : USize) (hnU : nU.toNat = n)
    (f : (i : Nat) → i < n → β → β) (acc : β) (hf : ∀ i hi, f i hi acc = acc) :
    ∀ (k : Nat) (i : USize), i.toNat + k = n → uloop n nU hnU f i acc = acc
  | 0, i, hk => by
    rw [uloop]
    have h : ¬ i < nU := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
  | k + 1, i, hk => by
    rw [uloop]
    have h : i < nU := by rw [USize.lt_iff_toNat_lt]; lia
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte, hf]
    exact uloop_eq_self n nU hnU f acc hf k (i + 1) (by lia)

/-- `foldUntilLoop` is the fold of `f` over the positions `p, …, pEnd - 1` (`uloop`), when `f`
leaves `acc` unchanged on the entries `x` with `skip acc x`, and on every entry once `stop acc`. -/
theorem foldUntilLoop_eq_uloop {δ : Type w} (f : δ → α → δ) (skip : δ → α → Bool)
    (stop : δ → Bool) (hskip : ∀ acc x, skip acc x = true → f acc x = acc)
    (hstop : ∀ acc x, stop acc = true → f acc x = acc) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) :
    ∀ (k : Nat) (p : USize) (hp : p.toNat ≤ pEnd.toNat) (acc : δ), p.toNat + k = pEnd.toNat →
      foldUntilLoop f skip stop b pEnd hEnd p hp acc =
        uloop pEnd.toNat pEnd rfl (fun i hi acc => f acc (get b i (by lia))) p acc := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro p hp acc hk
    rw [foldUntilLoop]
    split
    · rename_i hs
      rw [uloop_eq_self _ _ _ _ acc (fun i hi => hstop acc _ hs) k p hk]
    · have hq := skipRun_bounds (skip acc) b pEnd hEnd k p hp hk
      have hG := eq_skipRun (fun q => uloop pEnd.toNat pEnd rfl
          (fun i hi acc => f acc (get b i (by lia))) q acc) (skip acc) b pEnd hEnd
        (fun p q hp hq hs => by
          rw [uloop]
          have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; exact hp
          have hq' : q = p + 1 := by
            apply USize.toNat_inj.1
            rw [hq, USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
          simp only [h, ↓reduceDIte, hskip acc _ hs, hq']) k p hp hk
      rw [← hG]
      split
      · rename_i h
        have hq' := USize.lt_iff_toNat_lt.1 h
        have hq1 : (skipRun (skip acc) b pEnd hEnd p hp + 1).toNat =
            (skipRun (skip acc) b pEnd hEnd p hp).toNat + 1 :=
          USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
        rw [ih (pEnd.toNat - ((skipRun (skip acc) b pEnd hEnd p hp).toNat + 1)) (by lia) _ _ _
          (by lia)]
        conv => rhs; rw [uloop]
        simp only [h, ↓reduceDIte, uget_eq]
      · rename_i h
        rw [uloop]
        simp only [h, ↓reduceDIte]

/-- `foldFirstUntilRange` folds the range from its first entry: `foldFirstList` of its entries. -/
theorem foldFirstUntilRange_eq (f : α → α → α) (skip : α → α → Bool) (stop : α → Bool)
    (hskip : ∀ acc x, skip acc x = true → f acc x = acc)
    (hstop : ∀ acc x, stop acc = true → f acc x = acc) (init : α) (b : Buf α) (lo len : Nat)
    (h : lo + len ≤ size b) :
    foldFirstUntilRange f skip stop init b lo len h =
      foldFirstList f init (List.ofFn fun r : Fin len => (toArray b)[lo + r]'(by
        rw [← size_eq]; lia)) := by
  unfold foldFirstUntilRange
  split
  · rename_i hlen
    obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by lia⟩
    simp only [List.ofFn_succ, foldFirstList, Fin.val_zero, Nat.add_zero, Fin.val_succ]
    rw [List.foldl_ofFn_eq_fold]
    split
    · rename_i hs
      have hlo1 : (lo + 1).toUSize.toNat = lo + 1 := USize.toNat_ofNat_of_lt' (by lia)
      have hend : (lo + (n + 1)).toUSize.toNat = lo + (n + 1) := USize.toNat_ofNat_of_lt' hs
      rw [foldUntilLoop_eq_uloop f skip stop hskip hstop b _ _ n _ _ _ (by rw [hlo1, hend]; lia)]
      rw [uloop_eq_fold _ _ _ _ n _ _ (by rw [hlo1, hend]; lia)]
      simp only [get_eq', hlo1]
      congr 1
      funext r hr acc
      congr 2
      lia
    · simp only [get_eq']
      congr 1
      funext r hr acc
      congr 2
      lia
  · rename_i hlen
    obtain rfl : len = 0 := by lia
    rfl

/-! ### Positions of the best entries -/

/-- `argLoop` from a best entry than which no entry is better returns its position. -/
theorem argLoop_eq_of_forall (better : α → α → Bool) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) (bp : USize) (best : α) (hb : ∀ y, better y best = false) :
    ∀ (k : Nat) (p : USize), p.toNat + k = pEnd.toNat → argLoop better b pEnd hEnd p bp best = bp
  | 0, p, hk => by
    rw [argLoop]
    have h : ¬ p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
  | k + 1, p, hk => by
    rw [argLoop]
    have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hp1 : (p + 1).toNat = p.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte, hb, Bool.false_eq_true, ↓reduceIte]
    exact argLoop_eq_of_forall better b pEnd hEnd bp best hb k (p + 1) (by lia)

/-- `argUntilLoop` computes `argLoop`, when no entry is better than an entry `x` with `stop x`. -/
theorem argUntilLoop_eq_argLoop (better : α → α → Bool) (stop : α → Bool)
    (hstop : ∀ x y, stop x = true → better y x = false) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) :
    ∀ (k : Nat) (p : USize) (hp : p.toNat ≤ pEnd.toNat) (bp : USize) (best : α),
      p.toNat + k = pEnd.toNat →
        argUntilLoop better stop b pEnd hEnd p hp bp best = argLoop better b pEnd hEnd p bp best := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro p hp bp best hk
    rw [argUntilLoop]
    have hq := skipRun_bounds (fun x => !better x best) b pEnd hEnd k p hp hk
    have hG := eq_skipRun (fun q => argLoop better b pEnd hEnd q bp best)
      (fun x => !better x best) b pEnd hEnd
      (fun p q hp hq hs => by
        rw [argLoop]
        have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; exact hp
        have hq' : q = p + 1 := by
          apply USize.toNat_inj.1
          rw [hq, USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hs
        simp only [h, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hq']) k p hp hk
    have hf := skipRun_found (fun x => !better x best) b pEnd hEnd k p hp hk
    rw [← hG]
    split
    · rename_i h
      have hq' := USize.lt_iff_toNat_lt.1 h
      have hq1 : (skipRun (fun x => !better x best) b pEnd hEnd p hp + 1).toNat =
          (skipRun (fun x => !better x best) b pEnd hEnd p hp).toNat + 1 :=
        USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
      have hb := hf _ (by lia) rfl hq'
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at hb
      conv => rhs; rw [argLoop]
      simp only [h, ↓reduceDIte, hb, ↓reduceIte, uget_eq]
      split
      · rename_i hs
        rw [argLoop_eq_of_forall better b pEnd hEnd _ _ (fun y => hstop _ y hs)
          (pEnd.toNat - ((skipRun (fun x => !better x best) b pEnd hEnd p hp).toNat + 1)) _
          (by lia)]
      · exact ih (pEnd.toNat - ((skipRun (fun x => !better x best) b pEnd hEnd p hp).toNat + 1))
          (by lia) _ _ _ _ (by lia)
    · rename_i h
      rw [argLoop]
      simp only [h, ↓reduceDIte]

omit [Storage α] in
theorem foldl_argBestStep_shift (better : α → α → Bool) :
    ∀ (xs : List α) (i j c : Nat) (x : α),
      (xs.foldl (argBestStep better) (i + c, x, j + c)).1 =
        (xs.foldl (argBestStep better) (i, x, j)).1 + c
  | [], _, _, _, _ => rfl
  | y :: ys, i, j, c, x => by
    simp only [List.foldl_cons, argBestStep]
    split
    · rw [show j + c + 1 = (j + 1) + c by lia, foldl_argBestStep_shift better ys j (j + 1) c y]
    · rw [show j + c + 1 = (j + 1) + c by lia, foldl_argBestStep_shift better ys i (j + 1) c x]

theorem argLoop_eq_foldl (better : α → α → Bool) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) :
    ∀ (k : Nat) (p bp : USize) (best : α) (hk : p.toNat + k = pEnd.toNat),
      (argLoop better b pEnd hEnd p bp best).toNat =
        ((List.ofFn fun r : Fin k => (toArray b)[p.toNat + r]'(by rw [← size_eq]; lia)).foldl
          (argBestStep better) (bp.toNat, best, p.toNat)).1
  | 0, p, bp, best, hk => by
    rw [argLoop]
    have h : ¬ p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, List.ofFn_zero, List.foldl_nil]
  | k + 1, p, bp, best, hk => by
    rw [argLoop]
    have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hp1 : (p + 1).toNat = p.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte, List.ofFn_succ, List.foldl_cons, argBestStep, get_eq',
      Fin.val_zero, Nat.add_zero, Fin.val_succ]
    split
    · rw [argLoop_eq_foldl better b pEnd hEnd k (p + 1) p _ (by lia)]
      simp only [hp1]
      congr 2
      congr 1
      funext r
      congr 1
      lia
    · rw [argLoop_eq_foldl better b pEnd hEnd k (p + 1) bp _ (by lia)]
      simp only [hp1]
      congr 2
      congr 1
      funext r
      congr 1
      lia

theorem argRange_eq (better : α → α → Bool) (stop : α → Bool)
    (hstop : ∀ x y, stop x = true → better y x = false) (b : Buf α) (lo len : Nat)
    (h : lo + len ≤ size b) (hlen : 0 < len) :
    argRange better stop b lo len h hlen =
      argBestList better (List.ofFn fun r : Fin len => (toArray b)[lo + r]'(by
        rw [← size_eq]; lia)) := by
  obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by lia⟩
  unfold argRange
  split
  · rename_i hs
    have hlo : lo.toUSize.toNat = lo := USize.toNat_ofNat_of_lt' (by lia)
    have hlo1 : (lo + 1).toUSize.toNat = lo + 1 := USize.toNat_ofNat_of_lt' (by lia)
    have hend : (lo + (n + 1)).toUSize.toNat = lo + (n + 1) := USize.toNat_ofNat_of_lt' hs
    have hl : argBestList better (List.ofFn fun r : Fin (n + 1) => (toArray b)[lo + r]'(by
        rw [← size_eq]; lia)) = (argLoop better b (lo + (n + 1)).toUSize
          (by rw [hend]; exact h) (lo + 1).toUSize lo.toUSize (get b lo (by lia))).toNat - lo := by
      rw [argLoop_eq_foldl better b _ _ n _ _ _ (by rw [hlo1, hend]; lia)]
      simp only [List.ofFn_succ, argBestList, Fin.val_zero, Nat.add_zero, Fin.val_succ, hlo, hlo1,
        get_eq']
      have e := foldl_argBestStep_shift better
        (List.ofFn fun r : Fin n => (toArray b)[lo + (r.1 + 1)]'(by rw [← size_eq]; lia)) 0 1 lo
        ((toArray b)[lo]'(by rw [← size_eq]; lia))
      rw [Nat.zero_add, Nat.add_comm 1 lo] at e
      have e2 : (List.ofFn fun r : Fin n => (toArray b)[lo + 1 + r.1]'(by rw [← size_eq]; lia)) =
          List.ofFn fun r : Fin n => (toArray b)[lo + (r.1 + 1)]'(by rw [← size_eq]; lia) := by
        congr 1
        funext r
        congr 1
        lia
      rw [e2, e]
      lia
    rw [hl]
    split
    · rename_i hst
      rw [argLoop_eq_of_forall better b _ _ _ _ (fun y => hstop _ y hst) n _ (by rw [hlo1, hend]; lia),
        hlo]
      lia
    · rw [argUntilLoop_eq_argLoop better stop hstop b _ _ n _ _ _ _ (by rw [hlo1, hend]; lia)]
  · simp only [get_eq']

theorem argLoopStride_eq_foldl (better : α → α → Bool) (b : Buf α) (s pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) (hs : 0 < s.toNat) (hsum : pEnd.toNat + s.toNat < USize.size)
    (lo : Nat) :
    ∀ (k i j : Nat) (p bp : USize) (best : α), p.toNat = lo + j * s.toNat →
      bp.toNat = lo + i * s.toNat → (hk : pEnd.toNat + s.toNat = p.toNat + k * s.toNat + 1) →
      (argLoopStride better b s pEnd hEnd hs hsum p bp best).toNat =
        lo + ((List.ofFn fun r : Fin k => (toArray b)[p.toNat + r * s.toNat]'(by
          rw [← size_eq]
          have : (r.1 + 1) * s.toNat ≤ k * s.toNat := Nat.mul_le_mul_right _ r.2
          rw [Nat.succ_mul] at this
          generalize r.1 * s.toNat = x at this ⊢
          generalize k * s.toNat = y at this hk
          lia)).foldl (argBestStep better) (i, best, j)).1 * s.toNat
  | 0, i, j, p, bp, best, hp, hbp, hk => by
    rw [argLoopStride]
    have h : ¬ p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, List.ofFn_zero, List.foldl_nil, hbp]
  | k + 1, i, j, p, bp, best, hp, hbp, hk => by
    have hlt : p.toNat < pEnd.toNat := by
      rw [Nat.succ_mul] at hk
      generalize k * s.toNat = y at hk
      lia
    rw [argLoopStride]
    have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; exact hlt
    have hps : (p + s).toNat = p.toNat + s.toNat := USize.toNat_add_of_lt (by lia)
    have hp' : (p + s).toNat = lo + (j + 1) * s.toNat := by
      rw [hps, hp, Nat.succ_mul, Nat.add_assoc]
    have hk' : pEnd.toNat + s.toNat = (p + s).toNat + k * s.toNat + 1 := by
      rw [hps, hk, Nat.succ_mul, Nat.add_right_comm p.toNat, Nat.add_assoc p.toNat]
      ac_rfl
    have hidx : ∀ r : Nat, (p + s).toNat + r * s.toNat = p.toNat + (r + 1) * s.toNat := by
      intro r
      rw [hps, Nat.succ_mul]
      ac_rfl
    simp only [h, ↓reduceDIte, List.ofFn_succ, List.foldl_cons, argBestStep, get_eq',
      Fin.val_zero, Nat.zero_mul, Nat.add_zero, Fin.val_succ]
    split
    · rw [argLoopStride_eq_foldl better b s pEnd hEnd hs hsum lo k j (j + 1) (p + s) p _ hp' hp hk']
      simp only [hidx]
    · rw [argLoopStride_eq_foldl better b s pEnd hEnd hs hsum lo k i (j + 1) (p + s) bp _ hp' hbp hk']
      simp only [hidx]

theorem argStride_eq (better : α → α → Bool) (b : Buf α) (lo s len : Nat)
    (h : lo + (len - 1) * s < size b) (hs : 0 < s) (hlen : 0 < len) :
    argStride better b lo s len h hs =
      argBestList better (List.ofFn fun r : Fin len => (toArray b)[lo + r * s]'(by
        rw [← size_eq]
        have : r.1 * s ≤ (len - 1) * s := Nat.mul_le_mul_right s (by have := r.2; lia)
        generalize r.1 * s = x at this ⊢
        generalize (len - 1) * s = y at this h
        lia)) := by
  obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by lia⟩
  unfold argStride
  split
  · rename_i hsz
    have hn : n + 1 - 1 = n := by lia
    have h' : lo + n * s < size b := by rwa [hn] at h
    have hlo : lo.toUSize.toNat = lo := USize.toNat_ofNat_of_lt' (by lia)
    have hlos : (lo + s).toUSize.toNat = lo + s := USize.toNat_ofNat_of_lt' (by lia)
    have hs' : s.toUSize.toNat = s := USize.toNat_ofNat_of_lt' (by lia)
    have hpe : (lo + (n + 1 - 1) * s + 1).toUSize.toNat = lo + n * s + 1 := by
      rw [hn]
      exact USize.toNat_ofNat_of_lt' (by generalize n * s = y at h' ⊢; lia)
    rw [argLoopStride_eq_foldl better b _ _ _ _ _ lo n 0 1 _ _ _
      (by rw [hlos, hs', Nat.one_mul]) (by rw [hlo, Nat.zero_mul, Nat.add_zero])
      (by rw [hpe, hlos, hs']; ac_rfl)]
    have hidx : ∀ r : Nat, lo + s + r * s = lo + (r + 1) * s := by
      intro r
      rw [Nat.succ_mul]
      ac_rfl
    simp only [hs', hlos, hidx, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs, List.ofFn_succ,
      argBestList, Fin.val_zero, Nat.zero_mul, Nat.add_zero, Fin.val_succ, get_eq']
  · simp only [get_eq']

end Storage

end Numeric
