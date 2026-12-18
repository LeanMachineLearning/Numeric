/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.Storage.Matmul
import all Numeric.Storage.Matmul
public import Numeric.Properties.Storage

/-!
# Properties of `Numeric.Storage.Matmul`

Each kernel computes, for each entry, the sum `Fin.foldl n (fun acc k => acc + a[i, k] * b[k, l]) 0`
of its specification, in this order: `toArray_matmulBuf` gives every entry of `matmulBuf`.
-/

public section

universe u

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

theorem get_congr {b : Buf α} {i j : Nat} (h : i = j) (hi : i < size b) (hj : j < size b) :
    get b i hi = get b j hj := by
  subst h
  rfl

/-- `dot1Loop` from the step `k` adds to `c` the products of the `m` remaining steps, from the
left. -/
theorem dot1Loop_eq [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32) (ao bo : Nat)
    (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, bo + k * qU.toNat < size b) :
    ∀ (m : Nat) (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
      (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c : α) (hm : k.toNat + m = n),
      dot1Loop a b n nU qU ao bo hn hsa hsb ha hb k ia ib hia hib c =
        Fin.foldl m (fun acc j => acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
          get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c
  | 0, k, ia, ib, hia, hib, c, hm => by
    rw [dot1Loop]
    have h : ¬ k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, Fin.foldl_zero]
  | m + 1, k, ia, ib, hia, hib, c, hm => by
    rw [dot1Loop]
    have h : k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [dot1Loop_eq a b n nU qU ao bo hn hsa hsb ha hb m (k + 1) _ _ _ _ _ (by rw [hk1]; lia),
      Fin.foldl_succ]
    congr 1
    · funext acc j
      congr 2
      · exact get_congr (by simp [hk1]; lia) _ _
      · exact get_congr (by simp [hk1]; lia) _ _
    · congr 2
      · exact get_congr (by rw [hia (by lia)]; simp) _ _
      · exact get_congr (by rw [hib (by lia)]; simp) _ _

/-- `dot4Loop` from the step `k` appends the four sums of `dot1Loop_eq` for the columns `bo`, …,
`bo + 3` of `b`. -/
theorem toArray_dot4Loop [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32) (ao bo : Nat)
    (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b) :
    ∀ (m : Nat) (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
      (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c0 c1 c2 c3 : α) (out : Buf α)
      (hm : k.toNat + m = n),
      toArray (dot4Loop a b n nU qU ao bo hn hsa hsb ha hb k ia ib hia hib c0 c1 c2 c3 out) =
        toArray out ++ #[
          Fin.foldl m (fun acc j =>
            acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
            get b (bo + (k.toNat + j) * qU.toNat)
              (Nat.add_lt_of_add_three_lt 0 (by decide) (hb _ (by have := j.isLt; lia)))) c0,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
            get b (bo + (k.toNat + j) * qU.toNat + 1)
              (Nat.add_lt_of_add_three_lt 1 (by decide) (hb _ (by have := j.isLt; lia)))) c1,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
            get b (bo + (k.toNat + j) * qU.toNat + 2)
              (Nat.add_lt_of_add_three_lt 2 (by decide) (hb _ (by have := j.isLt; lia)))) c2,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
            get b (bo + (k.toNat + j) * qU.toNat + 3)
              (Nat.add_lt_of_add_three_lt 3 (by decide) (hb _ (by have := j.isLt; lia)))) c3]
  | 0, k, ia, ib, hia, hib, c0, c1, c2, c3, out, hm => by
    rw [dot4Loop]
    have h : ¬ k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, toArray_push, Fin.foldl_zero, ← Array.append_singleton,
      Array.append_assoc]
    rfl
  | m + 1, k, ia, ib, hia, hib, c0, c1, c2, c3, out, hm => by
    rw [dot4Loop]
    have h : k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [toArray_dot4Loop a b n nU qU ao bo hn hsa hsb ha hb m (k + 1) _ _ _ _ _ _ _ _ _
      (by rw [hk1]; lia)]
    simp only [Fin.foldl_succ]
    have e1 : (ib.toUInt64 + 1).toNat = ib.toNat + 1 := UInt32.toNat_toUInt64_add_of_lt _ _ (by decide)
    have e2 : (ib.toUInt64 + 2).toNat = ib.toNat + 2 := UInt32.toNat_toUInt64_add_of_lt _ _ (by decide)
    have e3 : (ib.toUInt64 + 3).toNat = ib.toNat + 3 := UInt32.toNat_toUInt64_add_of_lt _ _ (by decide)
    have hia' := hia (by lia)
    have hib' := hib (by lia)
    refine congrArg (toArray out ++ ·) (congrArg List.toArray ?_)
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · congr 1
      · funext acc j
        congr 2
        · exact get_congr (by simp [hk1]; lia) _ _
        · have e : k.toNat + 1 + (j : Nat) = k.toNat + ((j : Nat) + 1) := by lia
          exact get_congr (by simp only [hk1, Fin.val_succ, e]) _ _
      · congr 2
        · exact get_congr (by rw [hia']; simp) _ _
        · exact get_congr (by simp [hib', e1, e2, e3]) _ _

/-- The entries appended by a fold whose step `i` appends the `w` entries `blk i`. -/
theorem toArray_fold_append {w : Nat} : ∀ (m : Nat) (step : (i : Nat) → i < m → Buf α → Buf α)
    (blk : (i : Nat) → i < m → Fin w → α)
    (_ : ∀ i hi out, toArray (step i hi out) = toArray out ++ Array.ofFn (blk i hi))
    (init : Buf α),
    toArray (Nat.fold m step init) = toArray init ++ Array.ofFn (fun e : Fin (m * w) =>
      blk (e / w) (Nat.div_lt_of_lt_mul' e.isLt) ⟨e % w, Nat.mod_lt_of_lt_mul e.isLt⟩)
  | 0, step, blk, hstep, init => by simp
  | m + 1, step, blk, hstep, init => by
    rw [Nat.fold_succ, hstep, toArray_fold_append m (fun i hi => step i (by lia))
      (fun i hi => blk i (by lia)) (fun i hi out => hstep i _ out), Array.append_assoc]
    congr 1
    apply Array.ext (by simp [Nat.succ_mul])
    intro e h₁ h₂
    simp only [Array.size_append, Array.size_ofFn] at h₁
    rw [Array.getElem_ofFn]
    have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at h₁)
    by_cases he : e < m * w
    · rw [Array.getElem_append_left (by simpa using he), Array.getElem_ofFn]
    · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
      have hq : e / w = m := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw).2 (by rw [Nat.succ_mul]; lia))
        · exact (Nat.le_div_iff_mul_le hw).2 (by lia)
      have hl : e % w = e - m * w := by
        have := Nat.div_add_mod' e w
        rw [hq] at this
        lia
      simp only [Array.size_ofFn]
      congr 1
      · exact hq.symm
      · exact Fin.ext hl.symm

/-- `pack4Loop` from the step `k` appends the four entries of the columns `bo`, …, `bo + 3` of `b`
in each of the `m` remaining rows. -/
theorem toArray_pack4Loop (b : Buf α) (n : Nat) (nU qU : UInt32) (bo : Nat) (hn : nU.toNat = n)
    (hsb : size b ≤ UInt32.size) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b) :
    ∀ (m : Nat) (k ib : UInt32) (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat)
      (out : Buf α) (hm : k.toNat + m = n),
      toArray (pack4Loop b n nU qU bo hn hsb hb k ib hib out) = toArray out ++
        Array.ofFn (fun e : Fin (m * 4) => get b (bo + (k.toNat + e / 4) * qU.toNat + e % 4)
          (Nat.add_lt_of_add_three_lt _ (by have := Nat.mod_lt e.val (show 0 < 4 by decide); lia)
            (hb _ (by have := e.isLt; lia))))
  | 0, k, ib, hib, out, hm => by
    rw [pack4Loop]
    have h : ¬ k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp [h]
  | m + 1, k, ib, hib, out, hm => by
    rw [pack4Loop]
    have h : k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [toArray_pack4Loop b n nU qU bo hn hsb hb m (k + 1) _ _ _ (by rw [hk1]; lia)]
    have e1 : (ib.toUInt64 + 1).toNat = ib.toNat + 1 := UInt32.toNat_toUInt64_add_of_lt _ _ (by decide)
    have e2 : (ib.toUInt64 + 2).toNat = ib.toNat + 2 := UInt32.toNat_toUInt64_add_of_lt _ _ (by decide)
    have e3 : (ib.toUInt64 + 3).toNat = ib.toNat + 3 := UInt32.toNat_toUInt64_add_of_lt _ _ (by decide)
    have hib' := hib (by lia)
    rw [toArray_push, toArray_push, toArray_push, toArray_push, Array.push_push_push_push_eq_append,
      Array.append_assoc]
    congr 1
    apply Array.ext (by simp; lia)
    intro i h₁ h₂
    simp only [Array.size_append, Array.size_ofFn, List.size_toArray, List.length_cons,
      List.length_nil] at h₁
    rw [Array.getElem_ofFn]
    by_cases hi : i < 4
    · rw [Array.getElem_append_left (by simpa using hi)]
      rcases (by lia : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
        exact get_congr (by simp [hib', e1, e2, e3]) _ _
    · have hi' : 4 ≤ i := by lia
      rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
      have ediv : k.toNat + 1 + (i - 4) / 4 = k.toNat + i / 4 := by lia
      have emod : (i - 4) % 4 = i % 4 := by lia
      have eidx : ∀ s, s = 4 → bo + ((k + 1).toNat + (i - s) / 4) * qU.toNat + (i - s) % 4 =
          bo + (k.toNat + i / 4) * qU.toNat + i % 4 := by
        intro s hs
        subst hs
        rw [hk1, ediv, emod]
      exact get_congr (eidx _ (by simp)) _ _

theorem packPanels_bound {b : Buf α} {n q bo : Nat}
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) {e : Nat} (he : e < q / 4 * (n * 4)) :
    bo + e % (n * 4) / 4 * q + (4 * (e / (n * 4)) + e % (n * 4) % 4) < size b := by
  have h1 : e / (n * 4) < q / 4 := Nat.div_lt_of_lt_mul' he
  have h2 : e % (n * 4) < n * 4 := Nat.mod_lt_of_lt_mul he
  exact hb _ (by lia) _ (by lia)

theorem toArray_packPanels (b : Buf α) (n q bo : Nat) (hn : n < UInt32.size)
    (hq : q < UInt32.size) (hsb : size b ≤ UInt32.size)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) :
    toArray (packPanels b n q bo hn hq hsb hb) = Array.ofFn (fun e : Fin (q / 4 * (n * 4)) =>
      get b (bo + e % (n * 4) / 4 * q + (4 * (e / (n * 4)) + e % (n * 4) % 4))
        (packPanels_bound hb e.isLt)) := by
  have hqU : q.toUInt32.toNat = q := UInt32.toNat_ofNat_of_lt' hq
  unfold packPanels
  simp only [ufold_eq_fold]
  rw [toArray_fold_append (w := n * 4) _ _ (fun cb _hcb (e : Fin (n * 4)) =>
      get b (bo + e / 4 * q + (4 * cb + e % 4))
        (hb _ (by have := e.isLt; lia) _ (by have := Nat.mod_lt e.val (show 0 < 4 by decide); lia)))
      (fun cb hcb out => by
        rw [toArray_pack4Loop b n _ _ _ _ hsb _ n _ _ _ out (by simp)]
        congr 1
        apply Array.ext (by simp [Nat.mul_comm])
        intro e h₁ h₂
        simp only [Array.getElem_ofFn]
        exact get_congr (by simp [hqU]; lia) _ _),
    toArray_empty, Array.empty_append]

theorem get_packPanels (b : Buf α) (n q bo : Nat) (hn : n < UInt32.size)
    (hq : q < UInt32.size) (hsb : size b ≤ UInt32.size)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) {cb k j : Nat} (hk : k < n) (hj : j < 4)
    (h : cb * (n * 4) + k * 4 + j < size (packPanels b n q bo hn hq hsb hb))
    (h' : bo + k * q + (4 * cb + j) < size b) :
    get (packPanels b n q bo hn hq hsb hb) (cb * (n * 4) + k * 4 + j) h =
      get b (bo + k * q + (4 * cb + j)) h' := by
  rw [get_eq']
  simp only [toArray_packPanels, Array.getElem_ofFn]
  have hkj : k * 4 + j < n * 4 := by lia
  have hdiv : (cb * (n * 4) + k * 4 + j) / (n * 4) = cb := by
    rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt hkj,
      Nat.zero_add]
  have hmod : (cb * (n * 4) + k * 4 + j) % (n * 4) = k * 4 + j := by
    rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkj]
  have hk' : (k * 4 + j) / 4 = k := by lia
  have hj' : (k * 4 + j) % 4 = j := by lia
  exact get_congr (by rw [hdiv, hmod, hk', hj']) _ _

/-- A row built by a fold over blocks of four entries, then by a fold over the remaining entries
one by one. -/
theorem toArray_fold_blocks (q : Nat) (E : Fin q → α)
    (step4 : (cb : Nat) → cb < q / 4 → Buf α → Buf α)
    (step1 : (c : Nat) → c < q % 4 → Buf α → Buf α)
    (h4 : ∀ cb hcb out, toArray (step4 cb hcb out) =
      toArray out ++ Array.ofFn (fun j : Fin 4 => E ⟨4 * cb + j, by have := j.isLt; lia⟩))
    (h1 : ∀ c hc out, toArray (step1 c hc out) = toArray out ++
      Array.ofFn (fun _ : Fin 1 => E ⟨4 * (q / 4) + c, by have := Nat.div_add_mod q 4; lia⟩))
    (out : Buf α) :
    toArray (Nat.fold (q % 4) step1 (Nat.fold (q / 4) step4 out)) =
      toArray out ++ Array.ofFn E := by
  rw [toArray_fold_append (w := 1) _ _ _ h1, toArray_fold_append (w := 4) _ _ _ h4,
    Array.append_assoc]
  congr 1
  have hqd := Nat.div_add_mod q 4
  apply Array.ext (by simp; lia)
  intro l h₁ h₂
  simp only [Array.size_append, Array.size_ofFn] at h₁
  rw [Array.getElem_ofFn]
  by_cases hl : l < q / 4 * 4
  · rw [Array.getElem_append_left (by simpa using hl), Array.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only
    have := Nat.div_add_mod l 4
    lia
  · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [Array.size_ofFn, Nat.div_one]
    lia

/-- The step of `matmulRow` and `matmulRowPacked` for one of the last `q % 4` entries. -/
theorem toArray_push_dot1Loop [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo c : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ k < n, ao + k < size a)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) (hc : c < q % 4)
    (hb' : ∀ k < n, bo + 4 * (q / 4) + c + k * q.toUInt32.toNat < size b)
    (hia : UInt32.toNat 0 < n → ao.toUInt32.toNat = ao + UInt32.toNat 0)
    (hib : UInt32.toNat 0 < n → (bo + 4 * (q / 4) + c).toUInt32.toNat =
      bo + 4 * (q / 4) + c + UInt32.toNat 0 * q.toUInt32.toNat) (out : Buf α) :
    toArray (push out (dot1Loop a b n n.toUInt32 q.toUInt32 ao (bo + 4 * (q / 4) + c)
      (UInt32.toNat_ofNat_of_lt' hs.1) hs.2.2.1 hs.2.2.2 ha hb' 0 ao.toUInt32
      (bo + 4 * (q / 4) + c).toUInt32 hia hib 0)) =
    toArray out ++ Array.ofFn (fun _ : Fin 1 => Fin.foldl n (fun acc k =>
      acc + get a (ao + k) (ha k k.isLt) * get b (bo + k * q + (4 * (q / 4) + c))
        (hb k k.isLt _ (by have := Nat.div_add_mod q 4; lia))) 0) := by
  have hq : q.toUInt32.toNat = q := UInt32.toNat_ofNat_of_lt' hs.2.1
  rw [toArray_push, dot1Loop_eq a b n _ _ ao _ _ _ _ ha _ n _ _ _ _ _ _ (by simp),
    ← Array.append_singleton]
  congr 1
  apply Array.ext (by simp)
  intro i h₁ h₂
  have : i = 0 := by simp at h₁; lia
  subst this
  simp only [List.getElem_toArray, List.getElem_cons_zero, Array.getElem_ofFn]
  congr 1
  funext acc k
  congr 2
  · exact get_congr (by simp) _ _
  · exact get_congr (by simp [hq]; lia) _ _

theorem toArray_matmulRow [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ k < n, ao + k < size a)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) (out : Buf α) :
    toArray (matmulRow a b n q ao bo hs ha hb out) = toArray out ++ Array.ofFn (fun l : Fin q =>
      Fin.foldl n (fun acc k => acc + get a (ao + k) (ha k k.isLt) *
        get b (bo + k * q + l) (hb k k.isLt l l.isLt)) 0) := by
  have hq : q.toUInt32.toNat = q := UInt32.toNat_ofNat_of_lt' hs.2.1
  unfold matmulRow
  simp only [ufold_eq_fold]
  refine toArray_fold_blocks q _ _ _ (fun cb hcb out' => ?_)
    (fun c hc out' => toArray_push_dot1Loop a b n q ao bo c hs ha hb hc _ _ _ out') out
  rw [toArray_dot4Loop a b n _ _ ao _ _ _ _ ha _ n _ _ _ _ _ _ _ _ _ _ (by simp)]
  congr 1
  apply Array.ext (by simp)
  intro j h₁ h₂
  simp only [Array.getElem_ofFn]
  have hj : j < 4 := by simpa using h₂
  have key : ∀ (x : Nat) (hx : x < size b) (y : Nat) (hy : y < size b), x = y →
      get b x hx = get b y hy := fun _ _ _ _ h => get_congr h _ _
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    congr 1
    funext acc k
    congr 2
    · exact get_congr (by simp) _ _
    · exact key _ _ _ _ (by simp [hq]; lia)

theorem toArray_matmulRowPacked [Add α] [Mul α] [Zero α] (a b pk : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (hpk : size pk = q / 4 * (n * 4)) (hpks : size pk ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b)
    (hget : ∀ cb < q / 4, ∀ k < n, ∀ j < 4, ∀ h h',
      get pk (cb * (n * 4) + k * 4 + j) h = get b (bo + k * q + (4 * cb + j)) h')
    (out : Buf α) :
    toArray (matmulRowPacked a b pk n q ao bo hs hpk hpks ha hb out) =
      toArray out ++ Array.ofFn (fun l : Fin q =>
        Fin.foldl n (fun acc k => acc + get a (ao + k) (ha k k.isLt) *
          get b (bo + k * q + l) (hb k k.isLt l l.isLt)) 0) := by
  unfold matmulRowPacked
  simp only [ufold_eq_fold]
  refine toArray_fold_blocks q _ _ _ (fun cb hcb out' => ?_)
    (fun c hc out' => toArray_push_dot1Loop a b n q ao bo c hs ha hb hc _ _ _ out') out
  rw [toArray_dot4Loop a pk n _ _ ao _ _ _ _ ha _ n _ _ _ _ _ _ _ _ _ _ (by simp)]
  congr 1
  apply Array.ext (by simp)
  intro j h₁ h₂
  simp only [Array.getElem_ofFn]
  have hj : j < 4 := by simpa using h₂
  have h4 : (4 : UInt32).toNat = 4 := rfl
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    congr 1
    funext acc k
    congr 2
    · exact get_congr (by simp) _ _
    · simp only [h4, UInt32.toNat_zero, Nat.zero_add]
      first
      | exact hget cb hcb k k.isLt 0 (by decide) _ _
      | exact hget cb hcb k k.isLt 1 (by decide) _ _
      | exact hget cb hcb k k.isLt 2 (by decide) _ _
      | exact hget cb hcb k k.isLt 3 (by decide) _ _

/-- `dot4RowsLoop` from the step `k` appends the four sums of `dot1Loop_eq` for the rows `ao`,
`ao + n`, `ao + 2 * n` and `ao + 3 * n` of `a`. -/
theorem toArray_dot4RowsLoop [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32)
    (ao bo : Nat) (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + 3 * n + k < size a) (hb : ∀ k < n, bo + k * qU.toNat < size b) :
    ∀ (m : Nat) (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
      (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c0 c1 c2 c3 : α) (out : Buf α)
      (hm : k.toNat + m = n),
      toArray (dot4RowsLoop a b n nU qU ao bo hn hsa hsb ha hb k ia ib hia hib c0 c1 c2 c3 out) =
        toArray out ++ #[
          Fin.foldl m (fun acc j =>
            acc + get a (ao + 0 * n + (k.toNat + j))
                (Nat.add_mul_add_lt_of_add_three_mul_add_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c0,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + 1 * n + (k.toNat + j))
                (Nat.add_mul_add_lt_of_add_three_mul_add_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c1,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + 2 * n + (k.toNat + j))
                (Nat.add_mul_add_lt_of_add_three_mul_add_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c2,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + 3 * n + (k.toNat + j))
                (Nat.add_mul_add_lt_of_add_three_mul_add_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c3]
  | 0, k, ia, ib, hia, hib, c0, c1, c2, c3, out, hm => by
    rw [dot4RowsLoop]
    have h : ¬ k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, toArray_push, Fin.foldl_zero, Array.push_push_push_push_eq_append]
  | m + 1, k, ia, ib, hia, hib, c0, c1, c2, c3, out, hm => by
    rw [dot4RowsLoop]
    have h : k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [toArray_dot4RowsLoop a b n nU qU ao bo hn hsa hsb ha hb m (k + 1) _ _ _ _ _ _ _ _ _
      (by rw [hk1]; lia)]
    simp only [Fin.foldl_succ]
    have e1 : (ia.toUInt64 + 1 * nU.toUInt64).toNat = ia.toNat + 1 * n := by
      rw [UInt32.toNat_toUInt64_add_mul_of_le _ _ _ (by decide), hn]; rfl
    have e2 : (ia.toUInt64 + 2 * nU.toUInt64).toNat = ia.toNat + 2 * n := by
      rw [UInt32.toNat_toUInt64_add_mul_of_le _ _ _ (by decide), hn]; rfl
    have e3 : (ia.toUInt64 + 3 * nU.toUInt64).toNat = ia.toNat + 3 * n := by
      rw [UInt32.toNat_toUInt64_add_mul_of_le _ _ _ (by decide), hn]; rfl
    have hia' := hia (by lia)
    have hib' := hib (by lia)
    refine congrArg (toArray out ++ ·) (congrArg List.toArray ?_)
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · congr 1
      · funext acc j
        congr 2
        · exact get_congr (by simp [hk1]; lia) _ _
        · have e : k.toNat + 1 + (j : Nat) = k.toNat + ((j : Nat) + 1) := by lia
          exact get_congr (by simp only [hk1, Fin.val_succ, e]) _ _
      · congr 2
        · exact get_congr (by
            first
            | (rw [hia']; simp)
            | (rw [e1, hia']; simp <;> lia)
            | (rw [e2, hia']; simp <;> lia)
            | (rw [e3, hia']; simp <;> lia)) _ _
        · exact get_congr (by rw [hib']; simp) _ _

theorem toArray_matmulCol [Add α] [Mul α] [Zero α] (a b : Buf α) (p n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ i < p, ∀ k < n, ao + i * n + k < size a)
    (hb : ∀ k < n, bo + k * q < size b) (out : Buf α) :
    toArray (matmulCol a b p n q ao bo hs ha hb out) = toArray out ++ Array.ofFn (fun i : Fin p =>
      Fin.foldl n (fun acc k => acc + get a (ao + i * n + k) (ha i i.isLt k k.isLt) *
        get b (bo + k * q) (hb k k.isLt)) 0) := by
  have hq : q.toUInt32.toNat = q := UInt32.toNat_ofNat_of_lt' hs.2.1
  unfold matmulCol
  simp only [ufold_eq_fold]
  refine toArray_fold_blocks p _ _ _ (fun rb hrb out' => ?_) (fun r hr out' => ?_) out
  · rw [toArray_dot4RowsLoop a b n _ _ _ bo _ _ _ _ _ n 0 _ _ _ _ _ _ _ _ _ (by simp)]
    congr 1
    apply Array.ext (by simp)
    intro j h₁ h₂
    simp only [Array.getElem_ofFn]
    have hj : j < 4 := by simpa using h₂
    rcases (by lia : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      funext acc k
      congr 2
      · exact get_congr (by simp only [UInt32.toNat_zero, Nat.zero_add, Nat.add_mul]; lia) _ _
      · exact get_congr (by simp [hq]) _ _
  · rw [toArray_push, dot1Loop_eq a b n _ _ _ bo _ _ _ _ _ n 0 _ _ _ _ _ (by simp),
      ← Array.append_singleton]
    congr 1
    apply Array.ext (by simp)
    intro i h₁ h₂
    have : i = 0 := by simp at h₁; lia
    subst this
    simp only [List.getElem_toArray, List.getElem_cons_zero, Array.getElem_ofFn]
    congr 1
    funext acc k
    congr 2
    · exact get_congr (by simp) _ _
    · exact get_congr (by simp [hq]) _ _

theorem toArray_matmulRowNat [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo : Nat)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b)
    (out : Buf α) :
    toArray (matmulRowNat a b n q ao bo ha hb out) = toArray out ++ Array.ofFn (fun l : Fin q =>
      Fin.foldl n (fun acc k => acc + get a (ao + k) (ha k k.isLt) *
        get b (bo + k * q + l) (hb k k.isLt l l.isLt)) 0) := by
  unfold matmulRowNat
  simp only [ufold_eq_fold]
  exact toArray_fold_push' _ _ _

/-- The entry `e` of `matmulBuf`, in the row `e % (p * q) / q` and the column `e % q` of the product
`e / (p * q)`: the sum of the products of the row of `a` by the column of `b`, accumulated from `0`
from the left. -/
theorem toArray_matmulBuf [Add α] [Mul α] [Zero α] (a b : Buf α) (nb p n q : Nat)
    (offs : (β : Nat) → β < nb → Nat × Nat) (h : ∀ β hβ, MatmulFits a b p n q (offs β hβ)) :
    toArray (matmulBuf a b nb p n q offs h) = Array.ofFn (fun e : Fin (nb * (p * q)) =>
      Fin.foldl n (fun acc k =>
        acc + get a ((offs (e / (p * q)) (Nat.div_lt_of_lt_mul' e.isLt)).1 +
            e % (p * q) / q * n + k)
          ((h _ _).1 _ (Nat.div_lt_of_lt_mul' (Nat.mod_lt_of_lt_mul e.isLt)) k k.isLt) *
          get b ((offs (e / (p * q)) (Nat.div_lt_of_lt_mul' e.isLt)).2 + k * q + e % (p * q) % q)
            ((h _ _).2 k k.isLt _ (Nat.mod_lt_of_lt_mul (Nat.mod_lt_of_lt_mul e.isLt)))) 0) := by
  unfold matmulBuf
  split
  · split
    · rename_i hq1
      simp only [ufold_eq_fold]
      rw [toArray_fold_append (w := p * q) _ _ (fun β hβ => fun e : Fin (p * q) =>
          Fin.foldl n (fun acc k =>
            acc + get a ((offs β hβ).1 + e / q * n + k)
              ((h _ _).1 _ (Nat.div_lt_of_lt_mul' e.isLt) k k.isLt) *
            get b ((offs β hβ).2 + k * q + e % q)
              ((h _ _).2 k k.isLt _ (Nat.mod_lt_of_lt_mul e.isLt))) 0)
        (fun β hβ out => by
          rw [toArray_matmulCol]
          congr 1
          apply Array.ext (by simp [hq1])
          intro e h₁ h₂
          simp only [Array.getElem_ofFn]
          congr 1
          funext acc k
          congr 2
          · exact get_congr (by simp only [hq1, Nat.div_one]) _ _
          · exact get_congr (by simp only [hq1, Nat.mod_one, Nat.add_zero]) _ _),
        toArray_empty, Array.empty_append]
    split
    · simp only [ufold_eq_fold]
      rw [toArray_fold_append (w := p * q) _ _ (fun β hβ => fun e : Fin (p * q) =>
          Fin.foldl n (fun acc k =>
            acc + get a ((offs β hβ).1 + e / q * n + k)
              ((h _ _).1 _ (Nat.div_lt_of_lt_mul' e.isLt) k k.isLt) *
            get b ((offs β hβ).2 + k * q + e % q)
              ((h _ _).2 k k.isLt _ (Nat.mod_lt_of_lt_mul e.isLt))) 0)
        (fun β hβ out => by
          rw [toArray_fold_append (w := q) _ _ (fun i hi => fun l : Fin q =>
            Fin.foldl n (fun acc k =>
              acc + get a ((offs β hβ).1 + i * n + k) ((h _ _).1 i hi k k.isLt) *
              get b ((offs β hβ).2 + k * q + l) ((h _ _).2 k k.isLt l l.isLt)) 0)
            (fun i hi out => toArray_matmulRowPacked (out := out)
              (hget := fun _ _ _ hk _ hj _ _ => get_packPanels (hk := hk) (hj := hj) ..) ..)]),
        toArray_empty, Array.empty_append]
    · simp only [ufold_eq_fold]
      rw [toArray_fold_append (w := p * q) _ _ (fun β hβ => fun e : Fin (p * q) =>
          Fin.foldl n (fun acc k =>
            acc + get a ((offs β hβ).1 + e / q * n + k)
              ((h _ _).1 _ (Nat.div_lt_of_lt_mul' e.isLt) k k.isLt) *
            get b ((offs β hβ).2 + k * q + e % q)
              ((h _ _).2 k k.isLt _ (Nat.mod_lt_of_lt_mul e.isLt))) 0)
        (fun β hβ out => by
          rw [toArray_fold_append (w := q) _ _ (fun i hi => fun l : Fin q =>
            Fin.foldl n (fun acc k =>
              acc + get a ((offs β hβ).1 + i * n + k) ((h _ _).1 i hi k k.isLt) *
              get b ((offs β hβ).2 + k * q + l) ((h _ _).2 k k.isLt l l.isLt)) 0)
            (fun i hi out => toArray_matmulRow ..)]),
        toArray_empty, Array.empty_append]
  · simp only [ufold_eq_fold]
    rw [toArray_fold_append (w := p * q) _ _ (fun β hβ => fun e : Fin (p * q) =>
        Fin.foldl n (fun acc k =>
          acc + get a ((offs β hβ).1 + e / q * n + k)
            ((h _ _).1 _ (Nat.div_lt_of_lt_mul' e.isLt) k k.isLt) *
          get b ((offs β hβ).2 + k * q + e % q) ((h _ _).2 k k.isLt _ (Nat.mod_lt_of_lt_mul e.isLt)))
          0)
      (fun β hβ out => by
        rw [toArray_fold_append (w := q) _ _ (fun i hi => fun l : Fin q => Fin.foldl n (fun acc k =>
          acc + get a ((offs β hβ).1 + i * n + k) ((h _ _).1 i hi k k.isLt) *
          get b ((offs β hβ).2 + k * q + l) ((h _ _).2 k k.isLt l l.isLt)) 0)
          (fun i hi out => toArray_matmulRowNat ..)]),
      toArray_empty, Array.empty_append]

end Storage

end Numeric
