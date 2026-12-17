/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Linalg
import all Numeric.NDArray.Linalg
import Numeric.NDArray.Join
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Linalg`

The theorems about the definitions of `Numeric.NDArray.Linalg`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Linalg`. Each entry of a product is a sum accumulated from
`0` from left to right, as `Fin.foldl`.

* `toArray_matmulBuf`: the kernel computes each entry of each product in the order of the
  specification.
* `getElem_matmulCore`, `getElem_matmulCore_matrix`, `matmulND?_eq`, `matmul?_matrix`: the entries
  of a batched matrix product.
* `matmul?`, case by case: two stacks of matrices (`isSome_matmul?_iff_of_two_le`,
  `shape_matmul?_of_two_le`, `getElem_matmul?_of_two_le`: the batch axes broadcast), a vector and a
  stack (`isSome_matmul?_vector_left_iff`, `shape_matmul?_vector_left`,
  `getElem_matmul?_vector_left`), a stack and a vector (`..._vector_right`), two vectors
  (`isSome_matmul?_vector_iff`, `getElem_matmul?_vector`), and a 0-dimensional factor
  (`matmul?_eq_none_of_ndim_eq_zero`).
* `getElem_tensordotCore`, and `isSome_tensordot?_iff`, `shape_tensordot?`, `getElem_tensordot?`:
  the entries of `tensordot` with an integer number of axes.
* `isSome_tensordotAxes?_iff`, `shape_tensordotAxes?`, `getElem_tensordotAxes?`: when `tensordot`
  with lists of axes succeeds, its shape and its entries.
* `isSome_tensordotAxes?_singleton_iff`, `shape_tensordotAxes?_singleton`,
  `getElem_tensordotAxes?_singleton`: the same over one axis of each factor, with the multi-indices
  of the factors written with `List.insertIdx`.
* `isSome_moveaxisLast?_iff`, `shape_moveaxisLast?`, `getElem_moveaxisLast?`: moving an axis to the
  end; the entry at `i ++ [t]` is the entry at `i` with `t` inserted at the axis.
* `isSome_vecdotCore?_iff`, `shape_vecdotCore?`, `getElem_vecdotCore?` (`vecdotCore?_eq_ofFn`):
  `vecdotCore?` succeeds when the axis is in range for both arrays, the contracted axes have the same
  length, and the other axes broadcast together, to the shape of the result. The entry at `J` is the
  sum over `k` of the products of the entries of `a` and `b` at `J` broadcast to their other axes,
  with `k` inserted at the contracted axis.
* `getElem_conjugate`: `conjugate` conjugates each entry (`Conjugate.conj`, the identity on real
  types).
* `isSome_vecdot?_iff`, `shape_vecdot?`, `getElem_vecdot?`: `vecdot?` is `vecdotCore?` on the
  conjugates of the entries of `a`, as the array API's `vecdot`.
-/

public section


universe u

namespace Numeric

open Shape

theorem InBounds.take_append {J : List Nat} {s t : Shape} (h : InBounds J (s ++ t)) :
    InBounds (J.take s.length) s := by
  have hl := h.length_eq
  rw [← List.take_append_drop s.length J] at h
  exact h.append_left (by simp [List.length_append] at hl; simp; lia)

theorem InBounds.drop_append {J : List Nat} {s t : Shape} (h : InBounds J (s ++ t)) :
    InBounds (J.drop s.length) t := by
  have hl := h.length_eq
  rw [← List.take_append_drop s.length J] at h
  exact h.append_right (by simp [List.length_append] at hl; simp; lia)

/-- The entries of a valid multi-index of a shape `[p, q]`. -/
theorem InBounds.pair {J : List Nat} {p q : Nat} (h : InBounds J [p, q]) :
    J.getD 0 0 < p ∧ J.getD 1 0 < q := by
  match J, h with
  | [i, l], h => exact ⟨h.1, h.2.1⟩

/-- A shape with at least two axes is its batch shape followed by its last two axes. -/
theorem eq_take_append_pair (s : Shape) (h : 2 ≤ s.length) :
    s = s.take (s.length - 2) ++ [s.getD (s.length - 2) 0, s.getD (s.length - 1) 0] := by
  conv => lhs; rw [← List.take_append_drop (s.length - 2) s]
  congr 1
  have hd : (s.drop (s.length - 2)).length = 2 := by simp; lia
  apply List.ext_getElem (by simp [hd])
  intro i h1 h2
  simp only [List.getElem_drop]
  have : i = 0 ∨ i = 1 := by simp at h2; lia
  rcases this with rfl | rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s.length - 2 < s.length by lia)]
  · have e : s.length - 2 + 1 = s.length - 1 := by lia
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s.length - 1 < s.length by lia), e]

/-! ### Matrix-product kernels

Each kernel computes, for each entry, the sum `Fin.foldl n (fun acc k => acc + a[i, k] * b[k, l]) 0`
of its specification, in this order (`toArray_matmulBuf`). -/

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
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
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

theorem add_lt_of_add_three_lt {x s : Nat} (j : Nat) (hj : j ≤ 3) (h : x + 3 < s) : x + j < s := by
  lia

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
              (add_lt_of_add_three_lt 0 (by decide) (hb _ (by have := j.isLt; lia)))) c0,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
            get b (bo + (k.toNat + j) * qU.toNat + 1)
              (add_lt_of_add_three_lt 1 (by decide) (hb _ (by have := j.isLt; lia)))) c1,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
            get b (bo + (k.toNat + j) * qU.toNat + 2)
              (add_lt_of_add_three_lt 2 (by decide) (hb _ (by have := j.isLt; lia)))) c2,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + (k.toNat + j)) (ha _ (by have := j.isLt; lia)) *
            get b (bo + (k.toNat + j) * qU.toNat + 3)
              (add_lt_of_add_three_lt 3 (by decide) (hb _ (by have := j.isLt; lia)))) c3]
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
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [toArray_dot4Loop a b n nU qU ao bo hn hsa hsb ha hb m (k + 1) _ _ _ _ _ _ _ _ _
      (by rw [hk1]; lia)]
    simp only [Fin.foldl_succ]
    have e1 : (ib.toUInt64 + 1).toNat = ib.toNat + 1 := uint32_toNat_toUInt64_add _ _ (by decide)
    have e2 : (ib.toUInt64 + 2).toNat = ib.toNat + 2 := uint32_toNat_toUInt64_add _ _ (by decide)
    have e3 : (ib.toUInt64 + 3).toNat = ib.toNat + 3 := uint32_toNat_toUInt64_add _ _ (by decide)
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
      blk (e / w) (div_lt_of_lt_mul' e.isLt) ⟨e % w, mod_lt_of_lt_mul' e.isLt⟩)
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

omit [Storage α] in
theorem push4_eq_append (xs : Array α) (x0 x1 x2 x3 : α) :
    (((xs.push x0).push x1).push x2).push x3 = xs ++ #[x0, x1, x2, x3] := by
  simp only [← Array.append_singleton, Array.append_assoc]
  rfl

/-- `pack4Loop` from the step `k` appends the four entries of the columns `bo`, …, `bo + 3` of `b`
in each of the `m` remaining rows. -/
theorem toArray_pack4Loop (b : Buf α) (n : Nat) (nU qU : UInt32) (bo : Nat) (hn : nU.toNat = n)
    (hsb : size b ≤ UInt32.size) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b) :
    ∀ (m : Nat) (k ib : UInt32) (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat)
      (out : Buf α) (hm : k.toNat + m = n),
      toArray (pack4Loop b n nU qU bo hn hsb hb k ib hib out) = toArray out ++
        Array.ofFn (fun e : Fin (m * 4) => get b (bo + (k.toNat + e / 4) * qU.toNat + e % 4)
          (add_lt_of_add_three_lt _ (by have := Nat.mod_lt e.val (show 0 < 4 by decide); lia)
            (hb _ (by have := e.isLt; lia))))
  | 0, k, ib, hib, out, hm => by
    rw [pack4Loop]
    have h : ¬ k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp [h]
  | m + 1, k, ib, hib, out, hm => by
    rw [pack4Loop]
    have h : k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [toArray_pack4Loop b n nU qU bo hn hsb hb m (k + 1) _ _ _ (by rw [hk1]; lia)]
    have e1 : (ib.toUInt64 + 1).toNat = ib.toNat + 1 := uint32_toNat_toUInt64_add _ _ (by decide)
    have e2 : (ib.toUInt64 + 2).toNat = ib.toNat + 2 := uint32_toNat_toUInt64_add _ _ (by decide)
    have e3 : (ib.toUInt64 + 3).toNat = ib.toNat + 3 := uint32_toNat_toUInt64_add _ _ (by decide)
    have hib' := hib (by lia)
    rw [toArray_push, toArray_push, toArray_push, toArray_push, push4_eq_append,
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
  have h1 : e / (n * 4) < q / 4 := div_lt_of_lt_mul' he
  have h2 : e % (n * 4) < n * 4 := mod_lt_of_lt_mul' he
  exact hb _ (by lia) _ (by lia)

theorem toArray_packPanels (b : Buf α) (n q bo : Nat) (hn : n < UInt32.size)
    (hq : q < UInt32.size) (hsb : size b ≤ UInt32.size)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) :
    toArray (packPanels b n q bo hn hq hsb hb) = Array.ofFn (fun e : Fin (q / 4 * (n * 4)) =>
      get b (bo + e % (n * 4) / 4 * q + (4 * (e / (n * 4)) + e % (n * 4) % 4))
        (packPanels_bound hb e.isLt)) := by
  have hqU : q.toUInt32.toNat = q := uint32_toNat_toUInt32 hq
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
      (uint32_toNat_toUInt32 hs.1) hs.2.2.1 hs.2.2.2 ha hb' 0 ao.toUInt32
      (bo + 4 * (q / 4) + c).toUInt32 hia hib 0)) =
    toArray out ++ Array.ofFn (fun _ : Fin 1 => Fin.foldl n (fun acc k =>
      acc + get a (ao + k) (ha k k.isLt) * get b (bo + k * q + (4 * (q / 4) + c))
        (hb k k.isLt _ (by have := Nat.div_add_mod q 4; lia))) 0) := by
  have hq : q.toUInt32.toNat = q := uint32_toNat_toUInt32 hs.2.1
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
  have hq : q.toUInt32.toNat = q := uint32_toNat_toUInt32 hs.2.1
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

theorem row_lt_of_lt {s ao n k : Nat} (ha : ∀ k < n, ao + 3 * n + k < s) {r : Nat} (hr : r ≤ 3)
    (hk : k < n) : ao + r * n + k < s := by
  have := ha k hk
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n hr
  lia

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
                (row_lt_of_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c0,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + 1 * n + (k.toNat + j))
                (row_lt_of_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c1,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + 2 * n + (k.toNat + j))
                (row_lt_of_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c2,
          Fin.foldl m (fun acc j =>
            acc + get a (ao + 3 * n + (k.toNat + j))
                (row_lt_of_lt ha (by decide) (by have := j.isLt; lia)) *
              get b (bo + (k.toNat + j) * qU.toNat) (hb _ (by have := j.isLt; lia))) c3]
  | 0, k, ia, ib, hia, hib, c0, c1, c2, c3, out, hm => by
    rw [dot4RowsLoop]
    have h : ¬ k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, toArray_push, Fin.foldl_zero, push4_eq_append]
  | m + 1, k, ia, ib, hia, hib, c0, c1, c2, c3, out, hm => by
    rw [dot4RowsLoop]
    have h : k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [toArray_dot4RowsLoop a b n nU qU ao bo hn hsa hsb ha hb m (k + 1) _ _ _ _ _ _ _ _ _
      (by rw [hk1]; lia)]
    simp only [Fin.foldl_succ]
    have e1 : (ia.toUInt64 + 1 * nU.toUInt64).toNat = ia.toNat + 1 * n := by
      rw [uint32_toNat_toUInt64_add_mul _ _ _ (by decide), hn]; rfl
    have e2 : (ia.toUInt64 + 2 * nU.toUInt64).toNat = ia.toNat + 2 * n := by
      rw [uint32_toNat_toUInt64_add_mul _ _ _ (by decide), hn]; rfl
    have e3 : (ia.toUInt64 + 3 * nU.toUInt64).toNat = ia.toNat + 3 * n := by
      rw [uint32_toNat_toUInt64_add_mul _ _ _ (by decide), hn]; rfl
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
  have hq : q.toUInt32.toNat = q := uint32_toNat_toUInt32 hs.2.1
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
        acc + get a ((offs (e / (p * q)) (div_lt_of_lt_mul' e.isLt)).1 +
            e % (p * q) / q * n + k)
          ((h _ _).1 _ (div_lt_of_lt_mul' (mod_lt_of_lt_mul' e.isLt)) k k.isLt) *
          get b ((offs (e / (p * q)) (div_lt_of_lt_mul' e.isLt)).2 + k * q + e % (p * q) % q)
            ((h _ _).2 k k.isLt _ (mod_lt_of_lt_mul' (mod_lt_of_lt_mul' e.isLt)))) 0) := by
  unfold matmulBuf
  split
  · split
    · rename_i hq1
      simp only [ufold_eq_fold]
      rw [toArray_fold_append (w := p * q) _ _ (fun β hβ => fun e : Fin (p * q) =>
          Fin.foldl n (fun acc k =>
            acc + get a ((offs β hβ).1 + e / q * n + k)
              ((h _ _).1 _ (div_lt_of_lt_mul' e.isLt) k k.isLt) *
            get b ((offs β hβ).2 + k * q + e % q)
              ((h _ _).2 k k.isLt _ (mod_lt_of_lt_mul' e.isLt))) 0)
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
              ((h _ _).1 _ (div_lt_of_lt_mul' e.isLt) k k.isLt) *
            get b ((offs β hβ).2 + k * q + e % q)
              ((h _ _).2 k k.isLt _ (mod_lt_of_lt_mul' e.isLt))) 0)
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
              ((h _ _).1 _ (div_lt_of_lt_mul' e.isLt) k k.isLt) *
            get b ((offs β hβ).2 + k * q + e % q)
              ((h _ _).2 k k.isLt _ (mod_lt_of_lt_mul' e.isLt))) 0)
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
            ((h _ _).1 _ (div_lt_of_lt_mul' e.isLt) k k.isLt) *
          get b ((offs β hβ).2 + k * q + e % q) ((h _ _).2 k k.isLt _ (mod_lt_of_lt_mul' e.isLt)))
          0)
      (fun β hβ out => by
        rw [toArray_fold_append (w := q) _ _ (fun i hi => fun l : Fin q => Fin.foldl n (fun acc k =>
          acc + get a ((offs β hβ).1 + i * n + k) ((h _ _).1 i hi k k.isLt) *
          get b ((offs β hβ).2 + k * q + l) ((h _ _).2 k k.isLt l l.isLt)) 0)
          (fun i hi out => toArray_matmulRowNat ..)]),
      toArray_empty, Array.empty_append]

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

theorem inBounds_matmulLeftIndex {A B batch : Shape} {p n q : Nat}
    (hbatch : broadcastShapes A B = some batch) {J : List Nat} (hJ : InBounds J (batch ++ [p, q]))
    {k : Nat} (hk : k < n) : InBounds (matmulLeftIndex A batch J k) (A ++ [p, n]) :=
  inBounds_append (inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes hbatch).1 hJ.take_append)
    ⟨hJ.drop_append.pair.1, hk, trivial⟩

theorem inBounds_matmulRightIndex {A B batch : Shape} {p n q : Nat}
    (hbatch : broadcastShapes A B = some batch) {J : List Nat} (hJ : InBounds J (batch ++ [p, q]))
    {k : Nat} (hk : k < n) : InBounds (matmulRightIndex B batch J k) (B ++ [n, q]) :=
  inBounds_append (inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes hbatch).2 hJ.take_append)
    ⟨hk, hJ.drop_append.pair.2, trivial⟩

theorem broadcastIndexAux_append {s t : Shape} {j k : List Nat} (h : j.length = s.length) :
    broadcastIndexAux (s ++ t) (j ++ k) = broadcastIndexAux s j ++ broadcastIndexAux t k := by
  induction s generalizing j with
  | nil => cases j <;> simp_all [broadcastIndexAux]
  | cons a s ih =>
    cases j with
    | nil => simp at h
    | cons x j => simp [broadcastIndexAux, ih (by simpa using h)]

theorem broadcastIndex_append_pair {A : Shape} {p n : Nat} {B' : List Nat} {i k : Nat}
    (hlen : A.length ≤ B'.length) (hi : i < p) (hk : k < n) :
    broadcastIndex (A ++ [p, n]) (B' ++ [i, k]) = broadcastIndex A B' ++ [i, k] := by
  unfold broadcastIndex
  have e : (B' ++ [i, k]).length - (A ++ [p, n]).length = B'.length - A.length := by simp
  rw [e, List.drop_append_of_le_length (by lia), broadcastIndexAux_append (by simp; lia)]
  congr 1
  simp only [broadcastIndexAux, List.cons.injEq, and_true]
  constructor
  · split <;> lia
  · split <;> lia

theorem flatIndex_append_pair {batch : Shape} {p n : Nat} {B' : List Nat} {i k : Nat}
    (hlen : B'.length = batch.length) :
    flatIndex (batch ++ [p, n]) (B' ++ [i, k]) = (flatIndex batch B' * p + i) * n + k := by
  have e1 : batch ++ [p, n] = (batch ++ [p]) ++ [n] := by simp
  have e2 : B' ++ [i, k] = (B' ++ [i]) ++ [k] := by simp
  rw [e1, e2, flatIndex_append_singleton (by simp [hlen]), flatIndex_append_singleton hlen]

theorem buf_getElem_eq (a : NDArray α) {i : List Nat} (hi : InBounds i a.shape) {k : Nat}
    (hk : k = flatIndex a.shape i) (h : k < (Storage.toArray a.buf).size) :
    (Storage.toArray a.buf)[k] = a[i] := by
  subst hk
  exact (getElem_eq_toArray a i hi).symm

theorem getElem_matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) (J : List Nat)
    (hJ : InBounds J (matmulCore a b A B batch p n q ha hb hbatch).shape) :
    (matmulCore a b A B batch p n q ha hb hbatch)[J] =
      Fin.foldl n (fun acc k =>
        acc + a[matmulLeftIndex A batch J k]'(ha ▸ inBounds_matmulLeftIndex hbatch
          (show InBounds J (batch ++ [p, q]) by simpa using hJ) k.2) *
          b[matmulRightIndex B batch J k]'(hb ▸ inBounds_matmulRightIndex hbatch
            (show InBounds J (batch ++ [p, q]) by simpa using hJ) k.2)) 0 := by
  have hJ' : InBounds J (batch ++ [p, q]) := hJ
  -- Split `J` into its batch coordinates `B'` and its row and column `i`, `l`.
  have hB' := hJ'.take_append
  have hil := hJ'.drop_append
  generalize hB'def : J.take batch.length = B' at hB'
  obtain ⟨i, l, hil_eq⟩ : ∃ i l, J.drop batch.length = [i, l] := by
    match h : J.drop batch.length, hil with
    | [i, l], _ => exact ⟨i, l, rfl⟩
  rw [hil_eq] at hil
  have hJeq : J = B' ++ [i, l] := by rw [← hB'def, ← hil_eq, List.take_append_drop]
  have hlen : B'.length = batch.length := hB'.length_eq
  have hi : i < p := hil.1
  have hl : l < q := hil.2.1
  have hβ : flatIndex batch B' < batch.size := flatIndex_lt hB'
  have hAB := broadcastsTo_of_broadcastShapes hbatch
  -- The position of `J`: the product `β`, the row `i` and the column `l` of the kernel.
  have hflat : flatIndex (batch ++ [p, q]) J = flatIndex batch B' * (p * q) + (i * q + l) := by
    rw [hJeq, flatIndex_append_pair hlen, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hil' : i * q + l < p * q := Storage.add_mul_lt hi hl
  have hdiv : flatIndex (batch ++ [p, q]) J / (p * q) = flatIndex batch B' := by
    rw [hflat, Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt hil',
      Nat.zero_add]
  have hmod : flatIndex (batch ++ [p, q]) J % (p * q) = i * q + l := by
    rw [hflat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hil']
  have hrow : (i * q + l) / q = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt hl, Nat.zero_add]
  have hcol : (i * q + l) % q = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  rw [getElem_eq_toArray]
  unfold matmulCore toArray
  simp only [Storage.toArray_matmulBuf, Array.getElem_ofFn]
  congr 1
  funext acc k
  congr 2
  · -- The entry of the first factor.
    have hlA : (broadcastIndex A B').length = A.length :=
      (inBounds_broadcastIndex hAB.1 hB').length_eq
    refine Storage.get_congr ?_ _ _
    rw [hdiv, hmod, hrow, batchPosFast_eq hAB.1 hβ, ha]
    simp only [batchPos, unflattenIndex_flatIndex hB', matmulLeftIndex, hB'def, hil_eq,
      List.getD_cons_zero, flatIndex_append_pair hlA, Nat.add_mul, Nat.mul_assoc]
  · -- The entry of the second factor.
    have hlB : (broadcastIndex B B').length = B.length :=
      (inBounds_broadcastIndex hAB.2 hB').length_eq
    refine Storage.get_congr ?_ _ _
    rw [hdiv, hmod, hcol, batchPosFast_eq hAB.2 hβ, hb]
    simp only [batchPos, unflattenIndex_flatIndex hB', matmulRightIndex, hB'def, hil_eq,
      List.getD_cons_succ, List.getD_cons_zero, flatIndex_append_pair hlB, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

/-- The product of two matrices: the entry at `[i, l]` is
`a[i, 0] * b[0, l] + ⋯ + a[i, n-1] * b[n-1, l]`, accumulated from `0` from left to right. -/
theorem getElem_matmulCore_matrix [Add α] [Mul α] [Zero α] (a b : NDArray α) (p n q : Nat)
    (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) (i l : Nat)
    (h : InBounds [i, l] (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self [])).shape) :
    (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self []))[[i, l]] =
      Fin.foldl n (fun acc k =>
        acc + a[[i, k.val]]'(by rw [ha]; exact ⟨h.1, k.2, trivial⟩) *
          b[[k.val, l]]'(by rw [hb]; exact ⟨k.2, h.2.1, trivial⟩)) 0 := by
  rw [getElem_matmulCore]
  rfl

theorem splitLast2?_append : (A : Shape) → (p n : Nat) → splitLast2? (A ++ [p, n]) = some (A, p, n)
  | [], _, _ => rfl
  | [x], p, n => rfl
  | x :: y :: A, p, n => by
    have ih := splitLast2?_append (y :: A) p n
    obtain ⟨z, rest, hzr⟩ : ∃ z rest, A ++ [p, n] = z :: rest := by
      cases A with
      | nil => exact ⟨p, [n], rfl⟩
      | cons a A => exact ⟨a, A ++ [p, n], rfl⟩
    simp only [List.cons_append, hzr] at ih ⊢
    simp [splitLast2?, ih]

/-- On stacks of matrices whose shapes fit, `matmulND?` is `matmulCore`. -/
theorem matmulND?_eq [Add α] [Mul α] [Zero α] {a b : NDArray α} {A B batch : Shape} {p n q : Nat}
    (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) :
    matmulND? a b = some (matmulCore a b A B batch p n q ha hb hbatch) := by
  unfold matmulND?
  split
  · rename_i A' p' n' B' n'' q' ha' hb'
    rw [ha, splitLast2?_append] at ha'
    rw [hb, splitLast2?_append] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha' hb'
    obtain ⟨rfl, rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    split
    · split
      · rename_i batch' hbatch'
        rw [hbatch] at hbatch'
        cases hbatch'
        rfl
      · rename_i hbatch'
        rw [hbatch] at hbatch'
        cases hbatch'
    · rename_i hne
      exact absurd rfl hne
  · rename_i hne
    exfalso
    exact hne _ _ _ _ _ _ (by rw [ha, splitLast2?_append]) (by rw [hb, splitLast2?_append])

/-- `matmul?` of two arrays with at least two axes each is `matmulND?`. -/
theorem matmul?_eq_matmulND? [Add α] [Mul α] [Zero α] {a b : NDArray α} (ha : 2 ≤ a.ndim)
    (hb : 2 ≤ b.ndim) : matmul? a b = matmulND? a b := by
  unfold matmul?
  unfold ndim at ha hb
  split <;> simp_all

/-- On two matrices whose shapes fit, `matmul?` returns their product, whose entry at `[i, l]` is
`a[i, 0] * b[0, l] + ⋯ + a[i, n-1] * b[n-1, l]` (`getElem_matmulCore_matrix`). -/
theorem matmul?_matrix [Add α] [Mul α] [Zero α] {a b : NDArray α} {p n q : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) :
    matmul? a b = some (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self [])) := by
  rw [matmul?_eq_matmulND? (by simp [ndim, ha]) (by simp [ndim, hb])]
  exact matmulND?_eq ha hb _

/-! ### Tensor contractions -/

theorem unflattenIndex_append {s t : Shape} {I T : Nat} (hI : I < s.size) (hT : T < t.size) :
    unflattenIndex (s ++ t) (I * t.size + T) = unflattenIndex s I ++ unflattenIndex t T := by
  apply flatIndex_injective (s := s ++ t)
  · exact inBounds_unflattenIndex (by
      rw [size_append]
      have : (I + 1) * t.size ≤ s.size * t.size := Nat.mul_le_mul_right _ hI
      rw [Nat.succ_mul] at this
      lia)
  · exact inBounds_append (inBounds_unflattenIndex hI) (inBounds_unflattenIndex hT)
  · rw [flatIndex_unflattenIndex (by
      rw [size_append]
      have : (I + 1) * t.size ≤ s.size * t.size := Nat.mul_le_mul_right _ hI
      rw [Nat.succ_mul] at this
      lia)]
    rw [flatIndex_append (by simp), flatIndex_unflattenIndex hI, flatIndex_unflattenIndex hT]

theorem inBounds_tdLeftIndex {a b : NDArray α} {n : Nat}
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) {i : List Nat} (hi : InBounds i (tdFree1 a n))
    {t : Nat} (ht : t < Shape.size (tdContracted b n)) :
    InBounds (i ++ unflattenIndex (tdContracted b n) t) a.shape := by
  rw [tdShape_left a b n h]
  exact inBounds_append hi (inBounds_unflattenIndex ht)

theorem inBounds_tdRightIndex {b : NDArray α} {n : Nat} {j : List Nat}
    (hj : InBounds j (tdFree2 b n)) {t : Nat} (ht : t < Shape.size (tdContracted b n)) :
    InBounds (unflattenIndex (tdContracted b n) t ++ j) b.shape := by
  rw [tdShape_right b n]
  exact inBounds_append (inBounds_unflattenIndex ht) hj

theorem unflattenIndex_pair {M N I J : Nat} (hJ : J < N) : unflattenIndex [M, N] (I * N + J) = [I, J] := by
  have hN : 0 < N := by lia
  simp [unflattenIndex_cons, Nat.add_comm (I * N), Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hJ,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hJ]

/-- The entry of `tensordot` at `i ++ j` is the sum, in the row-major order of the contracted
multi-indices `k`, of `a[i ++ k] * b[k ++ j]`, accumulated from `0`. -/
theorem getElem_tensordotCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat)
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) {i j : List Nat} (hi : InBounds i (tdFree1 a n))
    (hj : InBounds j (tdFree2 b n)) (hij : InBounds (i ++ j) (tensordotCore a b n h).shape) :
    (tensordotCore a b n h)[i ++ j] =
      Fin.foldl (Shape.size (tdContracted b n)) (fun acc t =>
        acc + a[i ++ unflattenIndex (tdContracted b n) t]'(inBounds_tdLeftIndex h hi t.isLt) *
          b[unflattenIndex (tdContracted b n) t ++ j]'(inBounds_tdRightIndex hj t.isLt)) 0 := by
  have hI := flatIndex_lt hi
  have hJ := flatIndex_lt hj
  refine (getElem_reshape (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _
    (shape_tdLeft a b n h) (shape_tdRight b n) (broadcastShapes_self [])) (tdFree1 a n ++ tdFree2 b n)
    _ (i ++ j) hij).trans ?_
  have hidx : unflattenIndex (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _
      (shape_tdLeft a b n h) (shape_tdRight b n) (broadcastShapes_self [])).shape
      (flatIndex (tdFree1 a n ++ tdFree2 b n) (i ++ j)) = [flatIndex (tdFree1 a n) i, flatIndex (tdFree2 b n) j] := by
    rw [shape_matmulCore, flatIndex_append hi.length_eq, List.nil_append]
    exact unflattenIndex_pair hJ
  rw [getElem_congr hidx]
  rw [getElem_matmulCore_matrix]
  congr 1
  funext acc t
  congr 2
  · unfold tdLeft
    rw [getElem_reshape]
    apply getElem_congr
    simp only [flatIndex_cons_cons, size_cons, size_nil, Nat.mul_one, flatIndex_nil_left,
      Nat.add_zero]
    conv => lhs; rw [tdShape_left a b n h]
    rw [unflattenIndex_append hI t.isLt, unflattenIndex_flatIndex hi]
  · unfold tdRight
    rw [getElem_reshape]
    apply getElem_congr
    simp only [flatIndex_cons_cons, size_cons, size_nil, Nat.mul_one, flatIndex_nil_left,
      Nat.add_zero]
    conv => lhs; rw [tdShape_right b n]
    rw [unflattenIndex_append t.isLt hJ, unflattenIndex_flatIndex hj]

/-- `matmul` is `matmul?` when the shapes fit. -/
theorem matmul_eq_of_matmul? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.matmul? b = some c) : a.matmul b = c := by
  unfold matmul
  rw [h]

/-- `tensordot` is `tensordot?` when the axes fit. -/
theorem tensordot_eq_of_tensordot? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n : Nat}
    (h : a.tensordot? b n = some c) : a.tensordot b n = c := by
  unfold tensordot
  rw [h]

/-! ### `tensordot` with lists of axes -/

/-- The shape of the free axes of a factor of `tensordot` with shape `s` and contracted axes `ax`. -/
@[expose] def tdFreeShape (s : Shape) (ax : List Nat) : Shape := (freeAxes s.length ax).map (s.getD · 0)

/-- The shape of the contracted axes `ax` of a factor of `tensordot` with shape `s`, in the order of
`ax`. -/
@[expose] def tdAxesShape (s : Shape) (ax : List Nat) : Shape := ax.map (s.getD · 0)

theorem nodup_of_tdAxes? {n : Nat} {axes : List Int} {ax : List Nat} (h : tdAxes? n axes = some ax) :
    ax.Nodup := by
  unfold tdAxes? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem lt_of_mapM_normalizeAxis {n : Nat} :
    ∀ {axes : List Int} {ax : List Nat}, axes.mapM (normalizeAxis n) = some ax → ∀ x ∈ ax, x < n
  | [], ax, h => by
    simp only [List.mapM_nil] at h
    cases h
    simp
  | y :: ys, ax, h => by
    rw [List.mapM_cons] at h
    cases hy : normalizeAxis n y with
    | none => simp [hy] at h
    | some b =>
      cases hys : ys.mapM (normalizeAxis n) with
      | none => simp [hy, hys] at h
      | some bs =>
        simp only [hy, hys, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact normalizeAxis_lt hy
        · exact lt_of_mapM_normalizeAxis hys x hx

theorem lt_of_tdAxes? {n : Nat} {axes : List Int} {ax : List Nat} (h : tdAxes? n axes = some ax) :
    ∀ x ∈ ax, x < n := by
  unfold tdAxes? at h
  split at h
  · rename_i ax' hm
    split at h
    · cases h
      exact lt_of_mapM_normalizeAxis hm
    · cases h
  · cases h

theorem isPermutation_freeAxes_append {n : Nat} {ax : List Nat} (hnd : ax.Nodup)
    (hlt : ∀ x ∈ ax, x < n) : IsPermutation (freeAxes n ax ++ ax) n := by
  unfold IsPermutation freeAxes
  have h1 := List.filter_append_perm (fun x => decide (x ∉ ax)) (List.range n)
  have h2 : List.Perm ((List.range n).filter (fun x => !decide (x ∉ ax))) ax := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd]
    intro x
    simp only [List.mem_filter, List.mem_range, decide_not, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlt x h, h⟩⟩
  exact (List.Perm.append_left _ h2).symm.trans h1

theorem isPermutation_append_freeAxes {n : Nat} {ax : List Nat} (hnd : ax.Nodup)
    (hlt : ∀ x ∈ ax, x < n) : IsPermutation (ax ++ freeAxes n ax) n :=
  List.perm_append_comm.trans (isPermutation_freeAxes_append hnd hlt)

theorem length_freeAxes {n : Nat} {ax : List Nat} (hnd : ax.Nodup) (hlt : ∀ x ∈ ax, x < n) :
    (freeAxes n ax).length = n - ax.length := by
  have := (isPermutation_freeAxes_append hnd hlt).length_eq
  rw [List.length_append] at this
  lia

theorem permuteShape_freeAxes_append (s : Shape) (ax : List Nat) :
    permuteShape s (freeAxes s.length ax ++ ax) = tdFreeShape s ax ++ tdAxesShape s ax := by
  simp [permuteShape, tdFreeShape, tdAxesShape]

theorem permuteShape_append_freeAxes (s : Shape) (ax : List Nat) :
    permuteShape s (ax ++ freeAxes s.length ax) = tdAxesShape s ax ++ tdFreeShape s ax := by
  simp [permuteShape, tdFreeShape, tdAxesShape]

@[simp] theorem length_tdAxesShape (s : Shape) (ax : List Nat) : (tdAxesShape s ax).length = ax.length := by
  simp [tdAxesShape]

theorem length_tdFreeShape {s : Shape} {ax : List Nat} (hnd : ax.Nodup) (hlt : ∀ x ∈ ax, x < s.length) :
    (tdFreeShape s ax).length = s.length - ax.length := by
  simp [tdFreeShape, length_freeAxes hnd hlt]

theorem permuteSource_range {n : Nat} {j : List Nat} (hj : j.length = n) :
    permuteSource (List.range n) n j = j := by
  apply List.ext_getElem (by simp [permuteSource, hj])
  intro m h1 h2
  have hm : m < n := by simpa [permuteSource] using h1
  have hidx : (List.range n).idxOf m = m := by
    have := List.nodup_range.idxOf_getElem m (by simpa using hm)
    simpa using this
  simp [permuteSource, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Permuting the axes by the identity gives the array itself. -/
theorem permuteDims_range (a : NDArray α) (hp : IsPermutation (List.range a.ndim) a.ndim) :
    a.permuteDims (List.range a.ndim) hp = a := by
  have hs : permuteShape a.shape (List.range a.ndim) = a.shape := by
    apply List.ext_getElem (by simp [permuteShape, ndim])
    intro m h1 h2
    simp [permuteShape, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  apply NDArray.ext (by rw [shape_permuteDims, hs])
  intro j h1 h2
  rw [getElem_permuteDims]
  exact getElem_congr (permuteSource_range h2.length_eq) _

theorem permuteDimsCopy?_eq (a : NDArray α) {p : List Nat} (hp : IsPermutation p a.ndim) :
    a.permuteDimsCopy? p = some (a.permuteDims p hp) := by
  unfold permuteDimsCopy?
  split
  · rename_i h
    subst h
    rw [permuteDims_range]
  · simp [permuteDims?, hp]

theorem inBounds_tdLeft {a : NDArray α} {axesA : List Int} {ax : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) {i : List Nat} (hi : InBounds i (tdFreeShape a.shape ax))
    {t : Nat} (ht : t < (tdAxesShape a.shape ax).size) :
    InBounds (permuteSource (freeAxes a.ndim ax ++ ax) a.ndim
      (i ++ unflattenIndex (tdAxesShape a.shape ax) t)) a.shape :=
  inBounds_permuteSource (isPermutation_freeAxes_append (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))
    (by simp only [permuteShape_freeAxes_append]; exact inBounds_append hi (inBounds_unflattenIndex ht))

theorem inBounds_tdRight {b : NDArray α} {axesB : List Int} {bx : List Nat}
    (hbx : tdAxes? b.ndim axesB = some bx) {C : Shape} (hC : C = tdAxesShape b.shape bx)
    {j : List Nat} (hj : InBounds j (tdFreeShape b.shape bx)) {t : Nat} (ht : t < C.size) :
    InBounds (permuteSource (bx ++ freeAxes b.ndim bx) b.ndim (unflattenIndex C t ++ j)) b.shape := by
  subst hC
  exact inBounds_permuteSource (isPermutation_append_freeAxes (nodup_of_tdAxes? hbx)
    (lt_of_tdAxes? hbx))
    (by simp only [permuteShape_append_freeAxes]; exact inBounds_append (inBounds_unflattenIndex ht) hj)

/-- `tensordotAxes?` with valid axes is `tensordot?` of the arrays whose contracted axes are moved
to the end of `a` and to the front of `b`. -/
theorem tensordotAxes?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) {axesA axesB : List Int}
    {ax bx : List Nat} (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx)
    (hlen : ax.length = bx.length) :
    a.tensordotAxes? b axesA axesB =
      (a.permuteDims (freeAxes a.ndim ax ++ ax) (isPermutation_freeAxes_append
        (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))).tensordot?
      (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))) ax.length := by
  unfold tensordotAxes?
  rw [hax, hbx]
  simp only [hlen, ↓reduceIte]
  rw [permuteDimsCopy?_eq a (isPermutation_freeAxes_append (nodup_of_tdAxes? hax)
    (lt_of_tdAxes? hax)), permuteDimsCopy?_eq b (isPermutation_append_freeAxes
    (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))]

theorem tensordotAxes?_eq_none_of_length [Add α] [Mul α] [Zero α] (a b : NDArray α)
    {axesA axesB : List Int} {ax bx : List Nat} (hax : tdAxes? a.ndim axesA = some ax)
    (hbx : tdAxes? b.ndim axesB = some bx) (hlen : ax.length ≠ bx.length) :
    a.tensordotAxes? b axesA axesB = none := by
  unfold tensordotAxes?
  rw [hax, hbx]
  simp [hlen]

/-- The shape check of `tensordot?` on the permuted arrays: the lengths of the paired axes agree. -/
theorem tdCheck_iff (a b : NDArray α) {axesA axesB : List Int} {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx)
    (hlen : ax.length = bx.length) :
    (a.permuteDims (freeAxes a.ndim ax ++ ax) (isPermutation_freeAxes_append
        (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))).shape.drop
      ((a.permuteDims (freeAxes a.ndim ax ++ ax) (isPermutation_freeAxes_append
        (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))).ndim - ax.length) =
      (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))).shape.take ax.length ↔
      tdAxesShape a.shape ax = tdAxesShape b.shape bx := by
  have hfa := length_tdFreeShape (s := a.shape) (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax)
  have hla : ax.length ≤ a.shape.length := by
    have := (isPermutation_freeAxes_append (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax)).length_eq
    simp only [List.length_append] at this
    simp only [ndim] at this
    lia
  simp only [ndim, shape_permuteDims, permuteShape_freeAxes_append, permuteShape_append_freeAxes,
    List.length_append, length_tdAxesShape, hfa]
  rw [show a.shape.length - ax.length + ax.length - ax.length = (tdFreeShape a.shape ax).length by
    rw [hfa]; lia, List.drop_left, hlen,
    List.take_left' (by rw [length_tdAxesShape])]

/-- `tensordotAxes?` succeeds exactly when the axes are valid, as many in both lists, and the
lengths of the paired axes agree. -/
theorem isSome_tensordotAxes?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    (a.tensordotAxes? b axesA axesB).isSome ↔
      ∃ ax bx, tdAxes? a.ndim axesA = some ax ∧ tdAxes? b.ndim axesB = some bx ∧
        tdAxesShape a.shape ax = tdAxesShape b.shape bx := by
  constructor
  · intro h
    cases hax : tdAxes? a.ndim axesA with
    | none => simp [tensordotAxes?, hax] at h
    | some ax =>
      cases hbx : tdAxes? b.ndim axesB with
      | none => simp [tensordotAxes?, hax, hbx] at h
      | some bx =>
        refine ⟨ax, bx, rfl, rfl, ?_⟩
        by_cases hlen : ax.length = bx.length
        · rw [tensordotAxes?_eq a b hax hbx hlen] at h
          unfold tensordot? at h
          split at h
          · rename_i hc
            exact (tdCheck_iff a b hax hbx hlen).1 hc
          · simp at h
        · rw [tensordotAxes?_eq_none_of_length a b hax hbx hlen] at h
          simp at h
  · rintro ⟨ax, bx, hax, hbx, hs⟩
    have hlen : ax.length = bx.length := by
      have := congrArg List.length hs
      simpa using this
    rw [tensordotAxes?_eq a b hax hbx hlen]
    unfold tensordot?
    simp only [(tdCheck_iff a b hax hbx hlen).2 hs, ↓reduceDIte, Option.isSome_some]

/-- When `tensordotAxes?` succeeds, the lengths of the paired axes agree. -/
theorem tdAxesShape_eq_of_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) :
    tdAxesShape a.shape ax = tdAxesShape b.shape bx := by
  obtain ⟨ax', bx', hax', hbx', hs⟩ := (isSome_tensordotAxes?_iff a b axesA axesB).1 (by simp [h])
  rw [hax] at hax'
  rw [hbx] at hbx'
  cases hax'
  cases hbx'
  exact hs

/-- The shape of `tensordotAxes?`: the free axes of `a`, then those of `b`, each in increasing
order. -/
theorem shape_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) :
    c.shape = tdFreeShape a.shape ax ++ tdFreeShape b.shape bx := by
  have hs := tdAxesShape_eq_of_tensordotAxes? h hax hbx
  have hlen : ax.length = bx.length := by simpa using congrArg List.length hs
  rw [tensordotAxes?_eq a b hax hbx hlen] at h
  unfold tensordot? at h
  split at h
  · cases h
    simp only [tensordotCore, shape_reshape, tdFree1, tdFree2, ndim, shape_permuteDims,
      permuteShape_freeAxes_append, permuteShape_append_freeAxes, List.length_append,
      length_tdAxesShape]
    have hfa := length_tdFreeShape (s := a.shape) (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax)
    rw [show (tdFreeShape a.shape ax).length + ax.length - ax.length =
      (tdFreeShape a.shape ax).length by lia, List.take_left, hlen,
      List.drop_left' (by rw [length_tdAxesShape])]
  · cases h

/-- A fold over the multi-indices of a shape, in row-major order, does not depend on how the shape
is written. -/
theorem foldl_unflattenIndex_congr {γ : Type u} {T C : Shape} (e : T = C) (init : γ)
    (f : γ → (k : List Nat) → InBounds k C → γ) :
    Fin.foldl T.size (fun acc t => f acc (unflattenIndex T t) (e ▸ inBounds_unflattenIndex t.isLt))
      init =
      Fin.foldl C.size (fun acc t => f acc (unflattenIndex C t) (inBounds_unflattenIndex t.isLt))
        init := by
  subst e; rfl

/-- The entry of `tensordotAxes?` at `i ++ j` (free coordinates of `a`, then of `b`) is the sum,
in the row-major order of the multi-indices `k` of the contracted axes (in the order of `axesA`), of
`a[…] * b[…]`, accumulated from `0`. The multi-index of `a` has the coordinates `i` at its free
axes and `k` at the axes `ax` (`permuteSource`), and that of `b` has `k` at the axes `bx` and `j`
at its free axes. -/
theorem getElem_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) {i j : List Nat}
    (hi : InBounds i (tdFreeShape a.shape ax)) (hj : InBounds j (tdFreeShape b.shape bx))
    (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (tdAxesShape a.shape ax).size (fun acc t =>
      acc + a[permuteSource (freeAxes a.ndim ax ++ ax) a.ndim
          (i ++ unflattenIndex (tdAxesShape a.shape ax) t)]'(inBounds_tdLeft hax hi t.isLt) *
        b[permuteSource (bx ++ freeAxes b.ndim bx) b.ndim
          (unflattenIndex (tdAxesShape a.shape ax) t ++ j)]'(inBounds_tdRight hbx
            (tdAxesShape_eq_of_tensordotAxes? h hax hbx) hj t.isLt)) 0 := by
  have hs := tdAxesShape_eq_of_tensordotAxes? h hax hbx
  have hlen : ax.length = bx.length := by simpa using congrArg List.length hs
  rw [tensordotAxes?_eq a b hax hbx hlen] at h
  unfold tensordot? at h
  split at h
  · rename_i hc
    cases h
    have hfa := length_tdFreeShape (s := a.shape) (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax)
    have e1 : tdFree1 (a.permuteDims (freeAxes a.ndim ax ++ ax) (isPermutation_freeAxes_append
        (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))) ax.length = tdFreeShape a.shape ax := by
      simp only [tdFree1, ndim, shape_permuteDims, permuteShape_freeAxes_append, List.length_append,
        length_tdAxesShape]
      rw [show (tdFreeShape a.shape ax).length + ax.length - ax.length =
        (tdFreeShape a.shape ax).length by lia, List.take_left]
    have e2 : tdFree2 (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))) ax.length = tdFreeShape b.shape bx := by
      simp only [tdFree2, ndim, shape_permuteDims, permuteShape_append_freeAxes, hlen]
      exact List.drop_left' (by rw [length_tdAxesShape])
    have e3 : tdContracted (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))) ax.length = tdAxesShape a.shape ax := by
      simp only [tdContracted, ndim, shape_permuteDims, permuteShape_append_freeAxes, hlen, hs]
      exact List.take_left' (by rw [length_tdAxesShape])
    rw [getElem_tensordotCore _ _ _ _ (e1 ▸ hi) (e2 ▸ hj)]
    simp only [getElem_permuteDims]
    exact foldl_unflattenIndex_congr e3 0 fun acc k hk =>
      acc + a[permuteSource (freeAxes a.ndim ax ++ ax) a.ndim (i ++ k)]'(inBounds_permuteSource
          (isPermutation_freeAxes_append (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))
          (by simp only [permuteShape_freeAxes_append]; exact inBounds_append hi hk)) *
        b[permuteSource (bx ++ freeAxes b.ndim bx) b.ndim (k ++ j)]'(inBounds_permuteSource
          (isPermutation_append_freeAxes (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))
          (by simp only [permuteShape_append_freeAxes, ← hs]; exact inBounds_append hk hj))
  · cases h

/-- `tensordotAxes!` is `tensordotAxes?` when the axes fit. -/
theorem tensordotAxes!_eq_of_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) :
    a.tensordotAxes! b axesA axesB = c := by
  unfold tensordotAxes!
  rw [h]

end NDArray

/-! ### Broadcasting with a 0-dimensional shape -/

theorem broadcastCombine_replicate_one_left : (t : Shape) →
    broadcastCombine (List.replicate t.length 1) t = some t
  | [] => rfl
  | b :: t => by
    simp only [List.length_cons, List.replicate_succ, broadcastCombine,
      broadcastCombine_replicate_one_left t]
    by_cases hb : b = 1
    · subst hb; simp
    · simp [hb, Ne.symm hb]

theorem broadcastCombine_replicate_one_right : (s : Shape) →
    broadcastCombine s (List.replicate s.length 1) = some s
  | [] => rfl
  | a :: s => by
    simp [List.replicate_succ, broadcastCombine, broadcastCombine_replicate_one_right s]

/-- A 0-dimensional shape broadcasts with any shape `t`, to `t`. -/
@[simp] theorem broadcastShapes_nil_left (t : Shape) : broadcastShapes [] t = some t := by
  simpa [broadcastShapes, padLeft] using broadcastCombine_replicate_one_left t

/-- Any shape `s` broadcasts with a 0-dimensional shape, to `s`. -/
@[simp] theorem broadcastShapes_nil_right (s : Shape) : broadcastShapes s [] = some s := by
  simpa [broadcastShapes, padLeft] using broadcastCombine_replicate_one_right s

@[simp] theorem broadcastIndex_nil (j : List Nat) : broadcastIndex [] j = [] := by
  simp [broadcastIndex, broadcastIndexAux]

/-! ### Contracting one axis of each factor

The products `dot`, `inner` and `vecdot` contract one axis of each factor. Their entries read the
factors at multi-indices with one coordinate inserted (`List.insertIdx`): the axes other than the
contracted axis `p` of an array with `n` axes are `(List.range n).erase p`, in increasing order. -/

section

open NDArray

theorem length_erase_range {n p : Nat} (hp : p < n) : ((List.range n).erase p).length = n - 1 := by
  rw [List.erase_range]; simp; lia

theorem getElem_erase_range {n p k : Nat} (hp : p < n) (hk : k < ((List.range n).erase p).length) :
    ((List.range n).erase p)[k] = if k < p then k else k + 1 := by
  have hk' : k < n - 1 := by rwa [length_erase_range hp] at hk
  simp only [List.erase_range, Nat.min_eq_right (Nat.le_of_lt hp)]
  rw [List.getElem_append]
  split
  · rename_i h
    simp only [List.length_range] at h
    simp [h]
  · rename_i h
    simp only [List.length_range] at h
    simp only [List.getElem_range', List.length_range, Nat.one_mul, h, ↓reduceIte]
    lia

theorem isPermutation_cons_erase_range {n p : Nat} (hp : p < n) :
    IsPermutation (p :: (List.range n).erase p) n :=
  (List.perm_cons_erase (List.mem_range.2 hp)).symm

theorem isPermutation_erase_range_append {n p : Nat} (hp : p < n) :
    IsPermutation ((List.range n).erase p ++ [p]) n :=
  (List.perm_append_singleton p _).trans (isPermutation_cons_erase_range hp)

/-- `permuteSource p n x` is the list `y` of length `n` with `y[p[k]] = x[k]` for every `k`. -/
theorem permuteSource_eq_of {P : List Nat} {n : Nat} (hP : IsPermutation P n) {x y : List Nat}
    (hx : x.length = n) (hy : y.length = n)
    (h : ∀ (k : Nat) (hk : k < n), y[P[k]'(by rw [hP.length_eq]; exact hk)]'(by
      rw [hy]; exact hP.lt_of_mem (List.getElem_mem _)) = x[k]'(by rw [hx]; exact hk)) :
    permuteSource P n x = y := by
  apply List.ext_getElem (by simp [permuteSource, hy])
  intro m h1 h2
  have hm : m < n := by simpa [permuteSource] using h1
  have hmem : m ∈ P := hP.mem hm
  have hidx : P.idxOf m < P.length := List.idxOf_lt_length_of_mem hmem
  have hidx' : P.idxOf m < n := by rwa [hP.length_eq] at hidx
  have := h (P.idxOf m) hidx'
  simp only [List.getElem_idxOf] at this
  simp only [permuteSource, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show P.idxOf m < x.length by rw [hx]; exact hidx'), Option.getD_some]
  exact this.symm

/-- Moving the axis `p` to the end: the source of `i ++ [t]` is `i` with `t` inserted at `p`. -/
theorem permuteSource_erase_range_append {n p : Nat} (hp : p < n) {i : List Nat}
    (hi : i.length = n - 1) (t : Nat) :
    permuteSource ((List.range n).erase p ++ [p]) n (i ++ [t]) = i.insertIdx p t := by
  have hl : (i.insertIdx p t).length = n := by
    rw [List.length_insertIdx]; split <;> lia
  refine permuteSource_eq_of (isPermutation_erase_range_append hp) (by simp; lia) hl ?_
  intro k hk
  by_cases hk' : k < n - 1
  · have hkl : k < ((List.range n).erase p).length := by rw [length_erase_range hp]; exact hk'
    simp only [List.getElem_append_left hkl, List.getElem_append_left (show k < i.length by lia)]
    rw [getElem_congr_idx (getElem_erase_range hp hkl)]
    split
    · rename_i h
      exact List.getElem_insertIdx_of_lt h _
    · rename_i h
      rw [List.getElem_insertIdx_of_gt (by lia)]
      simp
  · have e : k = n - 1 := by lia
    subst e
    have hP : ((List.range n).erase p ++ [p])[n - 1]'(by simp [length_erase_range hp]) = p := by
      rw [List.getElem_append_right (by rw [length_erase_range hp]; exact Nat.le_refl _)]
      simp [length_erase_range hp]
    have hx : (i ++ [t])[n - 1]'(by simp; lia) = t := by
      rw [List.getElem_append_right (by lia)]; simp [hi]
    rw [getElem_congr_idx hP, hx]
    exact List.getElem_insertIdx_self _

/-- Moving the axis `p` to the front: the source of `t :: j` is `j` with `t` inserted at `p`. -/
theorem permuteSource_cons_erase_range {n p : Nat} (hp : p < n) {j : List Nat}
    (hj : j.length = n - 1) (t : Nat) :
    permuteSource (p :: (List.range n).erase p) n (t :: j) = j.insertIdx p t := by
  have hl : (j.insertIdx p t).length = n := by
    rw [List.length_insertIdx]; split <;> lia
  refine permuteSource_eq_of (isPermutation_cons_erase_range hp) (by simp; lia) hl ?_
  intro k hk
  cases k with
  | zero => exact List.getElem_insertIdx_self _
  | succ k =>
    have hkl : k < ((List.range n).erase p).length := by rw [length_erase_range hp]; lia
    simp only [List.getElem_cons_succ]
    rw [getElem_congr_idx (getElem_erase_range hp hkl)]
    split
    · rename_i h
      exact List.getElem_insertIdx_of_lt h _
    · rename_i h
      rw [List.getElem_insertIdx_of_gt (by lia)]
      simp

/-- The lengths of the axes other than `p`. -/
theorem map_erase_range {s : Shape} {p : Nat} (hp : p < s.length) :
    ((List.range s.length).erase p).map (s.getD · 0) = s.eraseIdx p := by
  apply List.ext_getElem (by simp [length_erase_range hp, List.length_eraseIdx, hp])
  intro k h1 h2
  rw [List.getElem_map, getElem_erase_range hp (by simpa using h1), List.getElem_eraseIdx]
  have hk : k < s.length - 1 := by simpa [length_erase_range hp] using h1
  split
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < s.length by lia)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < s.length by lia)]

/-- A multi-index of the shape without the axis `p`, with a coordinate `t` of that axis inserted, is
a multi-index of the shape. -/
theorem InBounds.insertIdx_getD {s : Shape} {p : Nat} (hp : p < s.length) {i : List Nat}
    (hi : InBounds i (s.eraseIdx p)) {t : Nat} (ht : t < s.getD p 0) :
    InBounds (i.insertIdx p t) s :=
  hi.insertIdx_of_eraseIdx hp (by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at ht)

theorem freeAxes_singleton {n p : Nat} : freeAxes n [p] = (List.range n).erase p := by
  rw [freeAxes, List.Nodup.erase_eq_filter List.nodup_range]
  congr 1
  funext x
  by_cases hx : x = p <;> simp [hx]

theorem tdAxes?_singleton {n : Nat} {x : Int} {p : Nat} (h : normalizeAxis n x = some p) :
    tdAxes? n [x] = some [p] := by
  simp [tdAxes?, h]

theorem tdAxes?_singleton_eq_none {n : Nat} {x : Int} (h : normalizeAxis n x = none) :
    tdAxes? n [x] = none := by
  simp [tdAxes?, h]

theorem tdFreeShape_singleton {s : Shape} {p : Nat} (hp : p < s.length) :
    tdFreeShape s [p] = s.eraseIdx p := by
  rw [tdFreeShape, freeAxes_singleton, map_erase_range hp]

@[simp] theorem tdAxesShape_singleton (s : Shape) (p : Nat) : tdAxesShape s [p] = [s.getD p 0] := by
  rfl

theorem unflattenIndex_singleton (m t : Nat) : unflattenIndex [m] t = [t] := by
  simp

/-- A fold over `Fin n` does not depend on how `n` is written. -/
theorem foldl_fin_congr {γ : Type u} {n m : Nat} (e : n = m) (f : γ → Fin m → γ) (init : γ) :
    Fin.foldl n (fun acc k => f acc (k.cast e)) init = Fin.foldl m f init := by
  subst e; rfl

end

namespace NDArray

variable {α : Type u} [Storage α]

/-- `tensordotAxes?` over one axis of each factor succeeds exactly when both axes are in range and
have the same length. -/
theorem isSome_tensordotAxes?_singleton_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (x y : Int) :
    (a.tensordotAxes? b [x] [y]).isSome ↔
      ∃ p q, normalizeAxis a.ndim x = some p ∧ normalizeAxis b.ndim y = some q ∧
        a.shape.getD p 0 = b.shape.getD q 0 := by
  rw [isSome_tensordotAxes?_iff]
  constructor
  · rintro ⟨ax, bx, hax, hbx, hs⟩
    cases hx : normalizeAxis a.ndim x with
    | none => rw [tdAxes?_singleton_eq_none hx] at hax; cases hax
    | some p =>
      cases hy : normalizeAxis b.ndim y with
      | none => rw [tdAxes?_singleton_eq_none hy] at hbx; cases hbx
      | some q =>
        rw [tdAxes?_singleton hx] at hax
        rw [tdAxes?_singleton hy] at hbx
        cases hax; cases hbx
        exact ⟨p, q, rfl, rfl, by simpa using hs⟩
  · rintro ⟨p, q, hp, hq, hs⟩
    exact ⟨[p], [q], tdAxes?_singleton hp, tdAxes?_singleton hq, by
      rw [tdAxesShape_singleton, tdAxesShape_singleton, hs]⟩

/-- The shape of `tensordotAxes?` over the axis `p` of `a` and the axis `q` of `b`: the other axes
of `a`, then the other axes of `b`. -/
theorem shape_tensordotAxes?_singleton [Add α] [Mul α] [Zero α] {a b c : NDArray α} {x y : Int}
    (h : a.tensordotAxes? b [x] [y] = some c) {p q : Nat} (hp : normalizeAxis a.ndim x = some p)
    (hq : normalizeAxis b.ndim y = some q) :
    c.shape = a.shape.eraseIdx p ++ b.shape.eraseIdx q := by
  rw [shape_tensordotAxes? h (tdAxes?_singleton hp) (tdAxes?_singleton hq),
    tdFreeShape_singleton (normalizeAxis_lt hp), tdFreeShape_singleton (normalizeAxis_lt hq)]

/-- When `tensordotAxes?` over one axis of each factor succeeds, the two axes have the same
length. -/
theorem getD_eq_of_tensordotAxes?_singleton [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {x y : Int} (h : a.tensordotAxes? b [x] [y] = some c) {p q : Nat}
    (hp : normalizeAxis a.ndim x = some p) (hq : normalizeAxis b.ndim y = some q) :
    a.shape.getD p 0 = b.shape.getD q 0 := by
  have := tdAxesShape_eq_of_tensordotAxes? h (tdAxes?_singleton hp) (tdAxes?_singleton hq)
  simpa using this

/-- The entries of `tensordotAxes?` over the axis `p` of `a` and the axis `q` of `b`, both of length
`n`: the entry at `i ++ j` is `a[i'₀] * b[j'₀] + ⋯ + a[i'ₙ₋₁] * b[j'ₙ₋₁]`, accumulated from `0` from
left to right, where `i'ₖ` is `i` with `k` inserted at `p` and `j'ₖ` is `j` with `k` inserted at
`q`. -/
theorem getElem_tensordotAxes?_singleton [Add α] [Mul α] [Zero α] {a b c : NDArray α} {x y : Int}
    (h : a.tensordotAxes? b [x] [y] = some c) {p q : Nat} (hp : normalizeAxis a.ndim x = some p)
    (hq : normalizeAxis b.ndim y = some q) {i j : List Nat} (hi : InBounds i (a.shape.eraseIdx p))
    (hj : InBounds j (b.shape.eraseIdx q)) (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (a.shape.getD p 0) (fun acc k =>
      acc + a[i.insertIdx p k]'(hi.insertIdx_getD (normalizeAxis_lt hp) k.isLt) *
        b[j.insertIdx q k]'(hj.insertIdx_getD (normalizeAxis_lt hq)
          (getD_eq_of_tensordotAxes?_singleton h hp hq ▸ k.isLt))) 0 := by
  have hpl := normalizeAxis_lt hp
  have hql := normalizeAxis_lt hq
  have hil : i.length = a.ndim - 1 := by
    rw [hi.length_eq, List.length_eraseIdx_of_lt hpl]; rfl
  have hjl : j.length = b.ndim - 1 := by
    rw [hj.length_eq, List.length_eraseIdx_of_lt hql]; rfl
  rw [getElem_tensordotAxes? h (tdAxes?_singleton hp) (tdAxes?_singleton hq)
    ((tdFreeShape_singleton hpl).symm ▸ hi) ((tdFreeShape_singleton hql).symm ▸ hj) hij]
  refine Eq.trans ?_ (foldl_fin_congr (n := (tdAxesShape a.shape [p]).size)
    (by simp only [tdAxesShape_singleton, size_cons, size_nil, Nat.mul_one]) _ 0)
  congr 1
  funext acc k
  congr 2
  · apply getElem_congr
    simp only [tdAxesShape_singleton, unflattenIndex_singleton, freeAxes_singleton]
    exact permuteSource_erase_range_append hpl hil k
  · apply getElem_congr
    simp only [tdAxesShape_singleton, unflattenIndex_singleton, freeAxes_singleton,
      List.singleton_append]
    exact permuteSource_cons_erase_range hql hjl k

end NDArray

/-! ### Moving an axis to the end -/

theorem insertIdx_eq_append {i : List Nat} {m : Nat} (h : i.length = m) (x : Nat) :
    i.insertIdx m x = i ++ [x] := by
  subst h; exact List.insertIdx_length_self

theorem erase_range_append_last {n : Nat} (hn : n ≠ 0) :
    (List.range n).erase (n - 1) ++ [n - 1] = List.range n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  rw [List.erase_range, Nat.add_sub_cancel, Nat.min_eq_right (by lia),
    show m + 1 - (m + 1) = 0 by lia, List.range'_zero, List.append_nil, List.range_succ]

namespace NDArray

variable {α : Type u} [Storage α]

theorem moveaxisPerm_last {n k : Nat} (hk : k < n) :
    moveaxisPerm n k (n - 1) = (List.range n).erase k ++ [k] := by
  unfold moveaxisPerm
  exact insertIdx_eq_append (length_erase_range hk) k

theorem permuteDims_congr (a : NDArray α) {p q : List Nat} (h : p = q) (hp : IsPermutation p a.ndim) :
    a.permuteDims p hp = a.permuteDims q (h ▸ hp) := by
  subst h; rfl

/-- `moveaxisLast?` with an axis in range permutes the axes: the other axes in order, then `k`. -/
theorem moveaxisLast?_eq (a : NDArray α) {k : Nat} (hk : k < a.ndim) :
    a.moveaxisLast? k = some (a.permuteDims ((List.range a.ndim).erase k ++ [k])
      (isPermutation_erase_range_append hk)) := by
  unfold moveaxisLast?
  split
  · rename_i h
    have e : (List.range a.ndim).erase k ++ [k] = List.range a.ndim := by
      rw [show k = a.ndim - 1 by lia]; exact erase_range_append_last (by lia)
    rw [permuteDims_congr a e, permuteDims_range]
  · simp only [moveaxis?, permuteDims?, moveaxisPerm_last hk, isPermutation_erase_range_append hk,
      hk, show a.ndim - 1 < a.ndim by lia, and_self, ↓reduceIte, ↓reduceDIte]

/-- `moveaxisLast?` succeeds exactly when the axis is in range. -/
theorem isSome_moveaxisLast?_iff (a : NDArray α) (k : Nat) :
    (a.moveaxisLast? k).isSome ↔ k < a.ndim := by
  constructor
  · intro h
    unfold moveaxisLast? at h
    split at h
    · lia
    · exact ((isSome_moveaxis? a k (a.ndim - 1)).1 h).1
  · intro hk
    simp [moveaxisLast?_eq a hk]

theorem lt_of_moveaxisLast? {a b : NDArray α} {k : Nat} (h : a.moveaxisLast? k = some b) :
    k < a.ndim :=
  (isSome_moveaxisLast?_iff a k).1 (by simp [h])

/-- The shape of `moveaxisLast?`: the other axes in order, then the axis `k`. -/
theorem shape_moveaxisLast? {a b : NDArray α} {k : Nat} (h : a.moveaxisLast? k = some b) :
    b.shape = a.shape.eraseIdx k ++ [a.shape.getD k 0] := by
  have hk := lt_of_moveaxisLast? h
  rw [moveaxisLast?_eq a hk] at h
  cases h
  simp only [shape_permuteDims, permuteShape, List.map_append, List.map_cons, List.map_nil]
  rw [show a.ndim = a.shape.length from rfl, map_erase_range hk]

/-- The entries of `moveaxisLast?`: the entry at `i ++ [t]` is the entry of `a` at `i` with `t`
inserted at the axis `k`. -/
theorem getElem_moveaxisLast? {a b : NDArray α} {k : Nat} (h : a.moveaxisLast? k = some b)
    {i : List Nat} {t : Nat} (hit : InBounds (i ++ [t]) b.shape) :
    b[i ++ [t]] = a[i.insertIdx k t]'(by
      have hit' := shape_moveaxisLast? h ▸ hit
      have hl : i.length = (a.shape.eraseIdx k).length := by
        have := hit'.length_eq; simp at this; lia
      exact (hit'.append_left hl).insertIdx_getD (lt_of_moveaxisLast? h)
        (hit'.append_right hl).1) := by
  have hk := lt_of_moveaxisLast? h
  have hit' := shape_moveaxisLast? h ▸ hit
  have hl : i.length = a.ndim - 1 := by
    have := hit'.length_eq
    simp [List.length_eraseIdx_of_lt (show k < a.shape.length from hk)] at this
    simp only [ndim]; lia
  rw [moveaxisLast?_eq a hk] at h
  cases h
  rw [getElem_permuteDims]
  exact getElem_congr (permuteSource_erase_range_append hk hl t) _

/-! ### Reshaping to a shape given by natural numbers -/

/-- `reshape?` to a shape of natural numbers with the right number of entries is `reshape`. -/
theorem reshape?_map_ofNat (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    a.reshape? (s.map Int.ofNat) = some (a.reshape s h) := by
  have hinf : inferShape a.shape.size (s.map Int.ofNat) = some s := by
    unfold inferShape
    have hc : (s.map Int.ofNat).countP (· < 0) = 0 :=
      List.countP_eq_zero.2 (by simp)
    have hm : ∀ t : Shape, (t.map Int.ofNat).map Int.toNat = t := by
      intro t
      induction t with
      | nil => rfl
      | cons x t ih => simp only [List.map_cons, ih]; rfl
    simp only [hc, hm]
  unfold reshape?
  simp only [hinf, h, ↓reduceDIte]

/-! ### `matmulND?` that fails -/

theorem matmulND?_eq_none_of_ne [Add α] [Mul α] [Zero α] {a b : NDArray α} {A B : Shape}
    {p n n' q : Nat} (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n', q]) (hn : n' ≠ n) :
    matmulND? a b = none := by
  unfold matmulND?
  split
  · rename_i A' p' m B' m' q' ha' hb'
    rw [ha, splitLast2?_append] at ha'
    rw [hb, splitLast2?_append] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha' hb'
    obtain ⟨rfl, rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    simp [hn]
  · rfl

theorem matmulND?_eq_none_of_broadcast [Add α] [Mul α] [Zero α] {a b : NDArray α} {A B : Shape}
    {p n q : Nat} (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = none) : matmulND? a b = none := by
  unfold matmulND?
  split
  · rename_i A' p' m B' m' q' ha' hb'
    rw [ha, splitLast2?_append] at ha'
    rw [hb, splitLast2?_append] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha' hb'
    obtain ⟨rfl, rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    simp only [↓reduceDIte]
    split
    · rename_i r hr
      rw [hbatch] at hr; cases hr
    · rfl
  · rfl

end NDArray

/-! ### `vecdot` -/

theorem insertIdx_append_singleton (l : List Nat) (x y : Nat) :
    (l ++ [x]).insertIdx l.length y = l ++ [y, x] := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [ih]

theorem unflattenIndex_append_single {s : Shape} {I : List Nat} (hI : InBounds I s) {n k : Nat}
    (hk : k < n) : unflattenIndex (s ++ [n]) (flatIndex s I * n + k) = I ++ [k] := by
  rw [← flatIndex_append_singleton hI.length_eq]
  exact unflattenIndex_flatIndex (inBounds_append hI ⟨hk, trivial⟩)

theorem unflattenIndex_append_one_one {s : Shape} {I : List Nat} (hI : InBounds I s) :
    unflattenIndex (s ++ [1, 1]) (flatIndex s I) = I ++ [0, 0] := by
  have e : flatIndex s I = flatIndex (s ++ [1, 1]) (I ++ [0, 0]) := by
    rw [NDArray.flatIndex_append_pair hI.length_eq]; simp
  rw [e]
  exact unflattenIndex_flatIndex (inBounds_append hI ⟨by decide, by decide, trivial⟩)

namespace NDArray

variable {α : Type u} [Storage α]

theorem reshape?_take_eq {c : NDArray α} {r : Shape} (hc : c.shape = r ++ [1, 1]) :
    c.reshape? ((c.shape.take (c.ndim - 2)).map Int.ofNat) =
      some (c.reshape r (by rw [hc, size_append]; simp)) := by
  have e : c.shape.take (c.ndim - 2) = r := by
    simp only [ndim, hc, List.length_append, List.length_cons, List.length_nil]
    rw [show r.length + (0 + 1 + 1) - 2 = r.length by lia, List.take_left]
  rw [e, reshape?_map_ofNat]

/-- The multi-index of `a` read by `vecdot` at the multi-index `J` of the result, for the coordinate
`k` of the contracted axis `ka`. -/
theorem inBounds_vecdot_left {s t r : Shape} {p : Nat} (hp : p < s.length)
    (hr : broadcastShapes (s.eraseIdx p) t = some r) {J : List Nat} (hJ : InBounds J r) {k : Nat}
    (hk : k < s.getD p 0) : InBounds ((broadcastIndex (s.eraseIdx p) J).insertIdx p k) s :=
  (inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes hr).1 hJ).insertIdx_getD hp hk

/-- The multi-index of `b` read by `vecdot` at the multi-index `J` of the result, for the coordinate
`k` of the contracted axis `kb`. -/
theorem inBounds_vecdot_right {s t r : Shape} {q : Nat} (hq : q < t.length)
    (hr : broadcastShapes s (t.eraseIdx q) = some r) {J : List Nat} (hJ : InBounds J r) {k : Nat}
    (hk : k < t.getD q 0) : InBounds ((broadcastIndex (t.eraseIdx q) J).insertIdx q k) t :=
  (inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes hr).2 hJ).insertIdx_getD hq hk

/-- `vecdotCore?` when the axes are in range, the contracted axes have the same length `n` and the
other axes broadcast to `r`: the array of shape `r` whose entry at `J` is
`a[J'₀] * b[J''₀] + ⋯ + a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to right, where
`J'ₖ` is `J` broadcast to the other axes of `a`, with `k` inserted at the axis `ka`, and `J''ₖ`
the same for `b`. -/
theorem vecdotCore?_eq_ofFn [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int} {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    (hn : a.shape.getD ka 0 = b.shape.getD kb 0) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) :
    a.vecdotCore? b axis = some (ofFn r fun J hJ => Fin.foldl (a.shape.getD ka 0) (fun acc k =>
      acc + a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(inBounds_vecdot_left
          (normalizeAxis_lt hka) hr hJ k.isLt) *
        b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
          (normalizeAxis_lt hkb) hr hJ (hn ▸ k.isLt))) 0) := by
  have hka' := normalizeAxis_lt hka
  have hkb' := normalizeAxis_lt hkb
  obtain ⟨a', ha'⟩ : ∃ a', a.moveaxisLast? ka = some a' := ⟨_, moveaxisLast?_eq a hka'⟩
  obtain ⟨b', hb'⟩ : ∃ b', b.moveaxisLast? kb = some b' := ⟨_, moveaxisLast?_eq b hkb'⟩
  have sa := shape_moveaxisLast? ha'
  have sb := shape_moveaxisLast? hb'
  unfold vecdotCore?
  simp only [hka, hkb, ha', hb']
  split
  · -- A single vector `b`.
    rename_i hb1
    have hEb : b.shape.eraseIdx kb = [] := by
      have := congrArg List.length sb
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by simp only [ndim] at hb1; lia)
    rw [hEb, broadcastShapes_nil_right] at hr
    cases hr
    have e1 : a'.reshape? [(Shape.size a'.shape.dropLast : Int), (a'.shape.getLastD 0 : Int)] =
        some (a'.reshape [Shape.size (a.shape.eraseIdx ka), a.shape.getD ka 0] (by
          rw [sa, size_append]; simp)) := by
      rw [← reshape?_map_ofNat, sa, List.dropLast_concat, List.getLastD_concat]
      rfl
    have e2 : b'.reshape? [(b'.shape.getLastD 0 : Int), 1] =
        some (b'.reshape [a.shape.getD ka 0, 1] (by rw [sb, hEb, hn]; simp)) := by
      rw [← reshape?_map_ofNat, sb, List.getLastD_concat, hn]
      rfl
    rw [e1, e2]
    simp only
    rw [matmulND?_eq (A := []) (B := []) (batch := []) (p := Shape.size (a.shape.eraseIdx ka))
      (n := a.shape.getD ka 0) (q := 1) (by simp) (by simp) (broadcastShapes_self [])]
    simp only
    rw [show a'.shape.dropLast = a.shape.eraseIdx ka by rw [sa, List.dropLast_concat],
      reshape?_map_ofNat _ _ (by simp)]
    congr 1
    apply NDArray.ext (by simp)
    intro J h1 h2
    have hJ : InBounds J (a.shape.eraseIdx ka) := by simpa using h2
    rw [getElem_reshape, getElem_ofFn]
    have hidx : unflattenIndex (matmulCore (a'.reshape [Shape.size (a.shape.eraseIdx ka),
        a.shape.getD ka 0] (by rw [sa, size_append]; simp))
        (b'.reshape [a.shape.getD ka 0, 1] (by rw [sb, hEb, hn]; simp)) [] [] []
        (Shape.size (a.shape.eraseIdx ka)) (a.shape.getD ka 0) 1 (by simp) (by simp)
        (broadcastShapes_self [])).shape (flatIndex (a.shape.eraseIdx ka) J) =
        [] ++ [flatIndex (a.shape.eraseIdx ka) J, 0] := by
      rw [shape_matmulCore, List.nil_append, List.nil_append]
      have := unflattenIndex_pair (M := Shape.size (a.shape.eraseIdx ka))
        (I := flatIndex (a.shape.eraseIdx ka) J)
        (N := 1) (J := 0) (by decide)
      simpa using this
    rw [getElem_congr hidx, getElem_matmulCore]
    congr 1
    funext acc k
    congr 2
    · rw [getElem_reshape]
      have hl : (broadcastIndex (a.shape.eraseIdx ka) J) = J := broadcastIndex_self hJ
      have hk : flatIndex [Shape.size (a.shape.eraseIdx ka), a.shape.getD ka 0]
          (matmulLeftIndex [] [] ([] ++ [flatIndex (a.shape.eraseIdx ka) J, 0]) k) =
          flatIndex (a.shape.eraseIdx ka) J * a.shape.getD ka 0 + k := by
        simp [matmulLeftIndex, broadcastIndex, broadcastIndexAux]
      rw [getElem_congr (by rw [hk, sa, unflattenIndex_append_single hJ k.isLt]),
        getElem_moveaxisLast? ha']
      exact getElem_congr (by rw [hl]) _
    · rw [getElem_reshape]
      have hk : flatIndex [a.shape.getD ka 0, 1]
          (matmulRightIndex [] [] ([] ++ [flatIndex (a.shape.eraseIdx ka) J, 0]) k) = k := by
        simp [matmulRightIndex, broadcastIndex, broadcastIndexAux]
      have hk' : unflattenIndex b'.shape k = [] ++ [k.val] := by
        rw [sb, hEb, List.nil_append, ← hn, unflattenIndex_singleton]; rfl
      rw [getElem_congr (by rw [hk, hk']), getElem_moveaxisLast? hb']
      exact getElem_congr (by rw [hEb, broadcastIndex_nil]) _
  · -- Stacks of vectors.
    rename_i hb1
    have e1 : a'.reshape? ((a'.shape.insertIdx (a'.ndim - 1) 1).map Int.ofNat) =
        some (a'.reshape (a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0]) (by
          rw [sa, size_append, size_append]; simp)) := by
      have e : a'.shape.insertIdx (a'.ndim - 1) 1 = a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0] := by
        rw [show a'.ndim - 1 = (a.shape.eraseIdx ka).length by simp [ndim, sa], sa,
          insertIdx_append_singleton]
      rw [e, reshape?_map_ofNat]
    have e2 : b'.reshape? ((b'.shape ++ [1]).map Int.ofNat) =
        some (b'.reshape (b.shape.eraseIdx kb ++ [a.shape.getD ka 0, 1]) (by
          rw [sb, hn, size_append, size_append]; simp)) := by
      have e : b'.shape ++ [1] = b.shape.eraseIdx kb ++ [a.shape.getD ka 0, 1] := by
        rw [sb, hn]; simp
      rw [e, reshape?_map_ofNat]
    rw [e1, e2]
    simp only
    rw [matmulND?_eq (A := a.shape.eraseIdx ka) (B := b.shape.eraseIdx kb) (batch := r) (p := 1)
      (n := a.shape.getD ka 0) (q := 1) (by simp) (by simp) hr]
    simp only
    refine (reshape?_take_eq (r := r) (by rw [shape_matmulCore])).trans ?_
    congr 1
    apply NDArray.ext (by simp)
    intro J h1 h2
    have hJ : InBounds J r := by simpa using h2
    have hAB := broadcastsTo_of_broadcastShapes hr
    have hJa := inBounds_broadcastIndex hAB.1 hJ
    have hJb := inBounds_broadcastIndex hAB.2 hJ
    rw [getElem_reshape, getElem_ofFn]
    rw [getElem_congr (j := J ++ [0, 0])
      (by rw [shape_matmulCore]; exact unflattenIndex_append_one_one hJ), getElem_matmulCore]
    congr 1
    funext acc k
    have htake : (J ++ [0, 0]).take r.length = J := by
      rw [← hJ.length_eq, List.take_left]
    have hdrop : (J ++ [0, 0]).drop r.length = [0, 0] := by
      rw [← hJ.length_eq, List.drop_left]
    congr 2
    · rw [getElem_reshape]
      have hk : flatIndex (a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0])
          (matmulLeftIndex (a.shape.eraseIdx ka) r (J ++ [0, 0]) k) =
          flatIndex (a.shape.eraseIdx ka) (broadcastIndex (a.shape.eraseIdx ka) J) *
            a.shape.getD ka 0 + k := by
        simp only [matmulLeftIndex, htake, hdrop]
        rw [flatIndex_append_pair hJa.length_eq]
        simp
      rw [getElem_congr (by rw [hk, sa, unflattenIndex_append_single hJa k.isLt]),
        getElem_moveaxisLast? ha']
    · rw [getElem_reshape]
      have hk : flatIndex (b.shape.eraseIdx kb ++ [a.shape.getD ka 0, 1])
          (matmulRightIndex (b.shape.eraseIdx kb) r (J ++ [0, 0]) k) =
          flatIndex (b.shape.eraseIdx kb) (broadcastIndex (b.shape.eraseIdx kb) J) *
            a.shape.getD ka 0 + k := by
        simp only [matmulRightIndex, htake, hdrop]
        rw [flatIndex_append_pair hJb.length_eq]
        simp
      rw [getElem_congr (by rw [hk, sb, ← hn, unflattenIndex_append_single hJb k.isLt]),
        getElem_moveaxisLast? hb']

/-- `vecdotCore?` fails when an axis is out of range. -/
theorem vecdotCore?_eq_none_of_axis [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int}
    (h : normalizeAxis a.ndim axis = none ∨ normalizeAxis b.ndim axis = none) :
    a.vecdotCore? b axis = none := by
  unfold vecdotCore?
  rcases h with h | h <;> simp [h]

/-- `vecdotCore?` fails when the contracted axes have different lengths, or when the other axes do not
broadcast together. -/
theorem vecdotCore?_eq_none [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int} {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    (h : a.shape.getD ka 0 ≠ b.shape.getD kb 0 ∨
      broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = none) :
    a.vecdotCore? b axis = none := by
  have hka' := normalizeAxis_lt hka
  have hkb' := normalizeAxis_lt hkb
  obtain ⟨a', ha'⟩ : ∃ a', a.moveaxisLast? ka = some a' := ⟨_, moveaxisLast?_eq a hka'⟩
  obtain ⟨b', hb'⟩ : ∃ b', b.moveaxisLast? kb = some b' := ⟨_, moveaxisLast?_eq b hkb'⟩
  have sa := shape_moveaxisLast? ha'
  have sb := shape_moveaxisLast? hb'
  unfold vecdotCore?
  simp only [hka, hkb, ha', hb']
  split
  · rename_i hb1
    have hEb : b.shape.eraseIdx kb = [] := by
      have := congrArg List.length sb
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by simp only [ndim] at hb1; lia)
    have hn : a.shape.getD ka 0 ≠ b.shape.getD kb 0 := by
      rcases h with h | h
      · exact h
      · rw [hEb, broadcastShapes_nil_right] at h; cases h
    have e1 : a'.reshape? [(Shape.size a'.shape.dropLast : Int), (a'.shape.getLastD 0 : Int)] =
        some (a'.reshape [Shape.size (a.shape.eraseIdx ka), a.shape.getD ka 0] (by
          rw [sa, size_append]; simp)) := by
      rw [← reshape?_map_ofNat, sa, List.dropLast_concat, List.getLastD_concat]
      rfl
    have e2 : b'.reshape? [(b'.shape.getLastD 0 : Int), 1] =
        some (b'.reshape [b.shape.getD kb 0, 1] (by rw [sb, hEb]; simp)) := by
      rw [← reshape?_map_ofNat, sb, List.getLastD_concat]
      rfl
    rw [e1, e2]
    simp only
    rw [matmulND?_eq_none_of_ne (A := []) (B := []) (p := Shape.size (a.shape.eraseIdx ka))
      (n := a.shape.getD ka 0) (n' := b.shape.getD kb 0) (q := 1) (by simp) (by simp)
      (Ne.symm hn)]
  · rename_i hb1
    have e1 : a'.reshape? ((a'.shape.insertIdx (a'.ndim - 1) 1).map Int.ofNat) =
        some (a'.reshape (a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0]) (by
          rw [sa, size_append, size_append]; simp)) := by
      have e : a'.shape.insertIdx (a'.ndim - 1) 1 =
          a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0] := by
        rw [show a'.ndim - 1 = (a.shape.eraseIdx ka).length by simp [ndim, sa], sa,
          insertIdx_append_singleton]
      rw [e, reshape?_map_ofNat]
    have e2 : b'.reshape? ((b'.shape ++ [1]).map Int.ofNat) =
        some (b'.reshape (b.shape.eraseIdx kb ++ [b.shape.getD kb 0, 1]) (by
          rw [sb, size_append, size_append]; simp)) := by
      have e : b'.shape ++ [1] = b.shape.eraseIdx kb ++ [b.shape.getD kb 0, 1] := by
        rw [sb]; simp
      rw [e, reshape?_map_ofNat]
    rw [e1, e2]
    simp only
    by_cases hn : a.shape.getD ka 0 = b.shape.getD kb 0
    · have hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = none := by
        rcases h with h | h
        · exact absurd hn h
        · exact h
      rw [matmulND?_eq_none_of_broadcast (A := a.shape.eraseIdx ka) (B := b.shape.eraseIdx kb)
        (p := 1) (n := a.shape.getD ka 0) (q := 1) (by simp) (by rw [shape_reshape, hn]) hr]
    · rw [matmulND?_eq_none_of_ne (A := a.shape.eraseIdx ka) (B := b.shape.eraseIdx kb) (p := 1)
        (n := a.shape.getD ka 0) (n' := b.shape.getD kb 0) (q := 1) (by simp) (by simp)
        (Ne.symm hn)]

/-- `vecdotCore?` succeeds exactly when the axis is in range for both arrays, the contracted axes have
the same length, and the other axes broadcast together. -/
theorem isSome_vecdotCore?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (axis : Int) :
    (a.vecdotCore? b axis).isSome ↔ ∃ ka kb, normalizeAxis a.ndim axis = some ka ∧
      normalizeAxis b.ndim axis = some kb ∧ a.shape.getD ka 0 = b.shape.getD kb 0 ∧
      (broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb)).isSome := by
  constructor
  · intro h
    cases hka : normalizeAxis a.ndim axis with
    | none => rw [vecdotCore?_eq_none_of_axis a b (Or.inl hka)] at h; cases h
    | some ka =>
      cases hkb : normalizeAxis b.ndim axis with
      | none => rw [vecdotCore?_eq_none_of_axis a b (Or.inr hkb)] at h; cases h
      | some kb =>
        refine ⟨ka, kb, rfl, rfl, ?_, ?_⟩
        · refine Classical.byContradiction fun hn => ?_
          rw [vecdotCore?_eq_none a b hka hkb (Or.inl hn)] at h; cases h
        · cases hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) with
          | none => rw [vecdotCore?_eq_none a b hka hkb (Or.inr hr)] at h; cases h
          | some r => rfl
  · rintro ⟨ka, kb, hka, hkb, hn, hr⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr
    rw [vecdotCore?_eq_ofFn a b hka hkb hn hr]
    rfl

/-- When `vecdotCore?` succeeds, the contracted axes have the same length. -/
theorem getD_eq_of_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {axis : Int}
    (h : a.vecdotCore? b axis = some c) {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) : a.shape.getD ka 0 = b.shape.getD kb 0 := by
  refine Classical.byContradiction fun hn => ?_
  rw [vecdotCore?_eq_none a b hka hkb (Or.inl hn)] at h
  cases h

/-- When `vecdotCore?` succeeds, the other axes broadcast together. -/
theorem isSome_broadcastShapes_of_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axis : Int} (h : a.vecdotCore? b axis = some c) {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb) :
    (broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb)).isSome := by
  cases hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) with
  | none => rw [vecdotCore?_eq_none a b hka hkb (Or.inr hr)] at h; cases h
  | some r => rfl

/-- The shape of `vecdotCore?`: the broadcast shape of the axes of `a` other than `ka` and the axes of
`b` other than `kb`. -/
theorem shape_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {axis : Int}
    (h : a.vecdotCore? b axis = some c) {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) : c.shape = r := by
  rw [vecdotCore?_eq_ofFn a b hka hkb (getD_eq_of_vecdotCore? h hka hkb) hr] at h
  rw [← Option.some.inj h]
  rfl

/-- The entries of `vecdotCore?`, the contracted axes having `n` entries: the entry at `J` is
`a[J'₀] * b[J''₀] + ⋯ + a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to right, where `J'ₖ`
is `J` broadcast to the axes of `a` other than `ka`, with `k` inserted at the axis `ka`, and `J''ₖ`
the same for `b`. -/
theorem getElem_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {axis : Int}
    (h : a.vecdotCore? b axis = some c) {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) (J : List Nat)
    (hJ : InBounds J c.shape) :
    c[J] = Fin.foldl (a.shape.getD ka 0) (fun acc k =>
      acc + a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(inBounds_vecdot_left
          (normalizeAxis_lt hka) hr (shape_vecdotCore? h hka hkb hr ▸ hJ) k.isLt) *
        b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
          (normalizeAxis_lt hkb) hr (shape_vecdotCore? h hka hkb hr ▸ hJ)
          (getD_eq_of_vecdotCore? h hka hkb ▸ k.isLt))) 0 := by
  have hn := getD_eq_of_vecdotCore? h hka hkb
  rw [vecdotCore?_eq_ofFn a b hka hkb hn hr] at h
  have e := Option.some.inj h
  subst e
  rw [getElem_ofFn]

end NDArray

/-! ### `tensordot` with an integer, and `matmul` of stacks of matrices -/

namespace NDArray

variable {α : Type u} [Storage α]

/-- `tensordot? a b n` succeeds exactly when the last `n` axes of `a` have the lengths of the first
`n` axes of `b`. -/
theorem isSome_tensordot?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat) :
    (a.tensordot? b n).isSome ↔ a.shape.drop (a.ndim - n) = b.shape.take n := by
  unfold tensordot?
  split <;> simp_all

theorem tensordot?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) {n : Nat}
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) : a.tensordot? b n = some (tensordotCore a b n h) := by
  unfold tensordot?
  simp only [h, ↓reduceDIte]

/-- The shape of `tensordot? a b n`: the free axes of `a` (all but its last `n`), then those of `b`
(all but its first `n`). -/
theorem shape_tensordot? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n : Nat}
    (h : a.tensordot? b n = some c) : c.shape = tdFree1 a n ++ tdFree2 b n := by
  have hc := (isSome_tensordot?_iff a b n).1 (by simp [h])
  rw [tensordot?_eq a b hc] at h
  rw [← Option.some.inj h]
  rfl

/-- The entries of `tensordot? a b n`: the entry at `i ++ j` (free coordinates of `a`, then of `b`)
is the sum of `a[i ++ k] * b[k ++ j]` over the multi-indices `k` of the contracted axes in
row-major order, accumulated from `0` from left to right. -/
theorem getElem_tensordot? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n : Nat}
    (h : a.tensordot? b n = some c) {i j : List Nat} (hi : InBounds i (tdFree1 a n))
    (hj : InBounds j (tdFree2 b n)) (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (Shape.size (tdContracted b n)) (fun acc t =>
      acc + a[i ++ unflattenIndex (tdContracted b n) t]'(inBounds_tdLeftIndex
          ((isSome_tensordot?_iff a b n).1 (by simp [h])) hi t.isLt) *
        b[unflattenIndex (tdContracted b n) t ++ j]'(inBounds_tdRightIndex hj t.isLt)) 0 := by
  have hc := (isSome_tensordot?_iff a b n).1 (by simp [h])
  rw [tensordot?_eq a b hc] at h
  have e := Option.some.inj h
  subst e
  exact getElem_tensordotCore a b n hc hi hj hij

/-- `matmul?` of two arrays with at least two axes each, of shapes `A ++ [p, n]` and
`B ++ [n', q]`, succeeds exactly when `n = n'` and the batch shapes `A` and `B` broadcast
together. -/
theorem isSome_matmul?_iff_of_two_le [Add α] [Mul α] [Zero α] {a b : NDArray α} {A B : Shape}
    {p n n' q : Nat} (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n', q]) :
    (a.matmul? b).isSome ↔ n' = n ∧ (broadcastShapes A B).isSome := by
  rw [matmul?_eq_matmulND? (by simp [ndim, ha]) (by simp [ndim, hb])]
  by_cases hn : n' = n
  · subst hn
    cases hr : broadcastShapes A B with
    | none => simp [matmulND?_eq_none_of_broadcast ha hb hr]
    | some r => simp [matmulND?_eq ha hb hr]
  · simp [matmulND?_eq_none_of_ne ha hb hn, hn]

/-- The shape of `matmul?` of stacks of matrices of shapes `A ++ [p, n]` and `B ++ [n, q]`: the
broadcast batch shape, then `[p, q]`. -/
theorem shape_matmul?_of_two_le [Add α] [Mul α] [Zero α] {a b c : NDArray α} {A B batch : Shape}
    {p n q : Nat} (h : a.matmul? b = some c) (ha : a.shape = A ++ [p, n])
    (hb : b.shape = B ++ [n, q]) (hbatch : broadcastShapes A B = some batch) :
    c.shape = batch ++ [p, q] := by
  rw [matmul?_eq_matmulND? (by simp [ndim, ha]) (by simp [ndim, hb]), matmulND?_eq ha hb hbatch]
    at h
  rw [← Option.some.inj h]
  rfl

/-- The entries of `matmul?` of stacks of matrices of shapes `A ++ [p, n]` and `B ++ [n, q]`: the
entry at `J ++ [i, l]` (`J` a multi-index of the broadcast batch shape) is
`a[J_A ++ [i, 0]] * b[J_B ++ [0, l]] + ⋯ + a[J_A ++ [i, n-1]] * b[J_B ++ [n-1, l]]`, accumulated
from `0` from left to right, where `J_A` and `J_B` are `J` broadcast to `A` and `B`. -/
theorem getElem_matmul?_of_two_le [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {A B batch : Shape} {p n q : Nat} (h : a.matmul? b = some c) (ha : a.shape = A ++ [p, n])
    (hb : b.shape = B ++ [n, q]) (hbatch : broadcastShapes A B = some batch) {J : List Nat}
    {i l : Nat} (hJ : InBounds (J ++ [i, l]) c.shape) :
    c[J ++ [i, l]] = Fin.foldl n (fun acc k =>
      acc + a[broadcastIndex A J ++ [i, k.val]]'(by
          have hJ' : InBounds (J ++ [i, l]) (batch ++ [p, q]) :=
            shape_matmul?_of_two_le h ha hb hbatch ▸ hJ
          have hl : J.length = batch.length := by have := hJ'.length_eq; simp at this; lia
          rw [ha]
          exact inBounds_append (inBounds_broadcastIndex
            (broadcastsTo_of_broadcastShapes hbatch).1 (hJ'.append_left hl))
            ⟨(hJ'.append_right hl).1, k.isLt, trivial⟩) *
        b[broadcastIndex B J ++ [k.val, l]]'(by
          have hJ' : InBounds (J ++ [i, l]) (batch ++ [p, q]) :=
            shape_matmul?_of_two_le h ha hb hbatch ▸ hJ
          have hl : J.length = batch.length := by have := hJ'.length_eq; simp at this; lia
          rw [hb]
          exact inBounds_append (inBounds_broadcastIndex
            (broadcastsTo_of_broadcastShapes hbatch).2 (hJ'.append_left hl))
            ⟨k.isLt, (hJ'.append_right hl).2.1, trivial⟩)) 0 := by
  have hJ' : InBounds (J ++ [i, l]) (batch ++ [p, q]) :=
    shape_matmul?_of_two_le h ha hb hbatch ▸ hJ
  have hl : J.length = batch.length := by have := hJ'.length_eq; simp at this; lia
  rw [matmul?_eq_matmulND? (by simp [ndim, ha]) (by simp [ndim, hb]), matmulND?_eq ha hb hbatch]
    at h
  have e := Option.some.inj h
  subst e
  rw [getElem_matmulCore]
  congr 1
  funext acc k
  congr 2
  · apply getElem_congr
    simp [matmulLeftIndex, ← hl]
  · apply getElem_congr
    simp [matmulRightIndex, ← hl]

end NDArray

/-! ### `matmul` with a vector -/

namespace NDArray

variable {α : Type u} [Storage α]

theorem reshape?_eraseIdx_eq {c : NDArray α} {B : Shape} {q : Nat} (hc : c.shape = B ++ [1, q]) :
    c.reshape? ((c.shape.eraseIdx (c.ndim - 2)).map Int.ofNat) =
      some (c.reshape (B ++ [q]) (by rw [hc, size_append, size_append]; simp)) := by
  have e : c.shape.eraseIdx (c.ndim - 2) = B ++ [q] := by
    simp only [ndim, hc, List.length_append, List.length_cons, List.length_nil]
    rw [show B.length + (0 + 1 + 1) - 2 = B.length by lia,
      List.eraseIdx_append_of_length_le (Nat.le_refl _)]
    simp
  rw [e, reshape?_map_ofNat]

theorem reshape?_dropLast_eq {c : NDArray α} {A : Shape} {p : Nat} (hc : c.shape = A ++ [p, 1]) :
    c.reshape? (c.shape.dropLast.map Int.ofNat) =
      some (c.reshape (A ++ [p]) (by rw [hc, size_append, size_append]; simp)) := by
  have e : c.shape.dropLast = A ++ [p] := by
    rw [hc, show A ++ [p, 1] = (A ++ [p]) ++ [1] by simp, List.dropLast_concat]
  rw [e, reshape?_map_ofNat]

theorem reshape?_pair (a : NDArray α) (x y : Nat) (h : Shape.size [x, y] = a.shape.size) :
    a.reshape? [(x : Int), (y : Int)] = some (a.reshape [x, y] h) :=
  reshape?_map_ofNat a [x, y] h

/-- `matmul?` of a vector of length `n` and a stack of matrices of shape `B ++ [n', q]` succeeds
exactly when `n' = n`. -/
theorem isSome_matmul?_vector_left_iff [Add α] [Mul α] [Zero α] {a b : NDArray α} {n n' q : Nat}
    {B : Shape} (ha : a.shape = [n]) (hb : b.shape = B ++ [n', q]) :
    (a.matmul? b).isSome ↔ n' = n := by
  have hr : a.reshape? [1, (n : Int)] = some (a.reshape [1, n] (by rw [ha]; simp)) :=
    reshape?_pair a 1 n (by rw [ha]; simp)
  unfold matmul?
  split
  · rename_i n0 n0' ha0 hb0
    rw [hb] at hb0
    have := congrArg List.length hb0
    simp at this
  · rename_i n0 ha0 hb0
    rw [ha] at ha0
    cases ha0
    simp only [hr, Option.bind_eq_bind, Option.bind_some]
    by_cases hn : n' = n
    · subst hn
      rw [matmulND?_eq (A := []) (B := B) (batch := B) (p := 1) (n := n') (q := q) (by simp) hb
        (broadcastShapes_nil_left B)]
      simp only [Option.bind_some, iff_true]
      rw [reshape?_eraseIdx_eq (by rw [shape_matmulCore])]
      rfl
    · rw [matmulND?_eq_none_of_ne (A := []) (B := B) (p := 1) (n := n) (n' := n') (q := q)
        (by simp) hb hn]
      simp [hn]
  · rename_i _ _ _ _ hne
    exact (hne n ha).elim
  · rename_i _ _ hne _ _
    exact (hne n ha).elim

/-- `matmul?` of a vector of length `n` and a stack of matrices of shape `B ++ [n, q]`: the product
of the row vector by each matrix, with the axis of the row removed. -/
theorem matmul?_vector_left_eq [Add α] [Mul α] [Zero α] {a b : NDArray α} {n q : Nat} {B : Shape}
    (ha : a.shape = [n]) (hb : b.shape = B ++ [n, q]) :
    a.matmul? b = some ((matmulCore (a.reshape [1, n] (by rw [ha]; simp)) b [] B B 1 n q
      (by simp) hb (broadcastShapes_nil_left B)).reshape (B ++ [q]) (by simp [size_append])) := by
  have hr : a.reshape? [1, (n : Int)] = some (a.reshape [1, n] (by rw [ha]; simp)) :=
    reshape?_pair a 1 n (by rw [ha]; simp)
  unfold matmul?
  split
  · rename_i n0 n0' ha0 hb0
    rw [hb] at hb0
    have := congrArg List.length hb0
    simp at this
  · rename_i n0 ha0 hb0
    rw [ha] at ha0
    cases ha0
    simp only [hr, Option.bind_eq_bind, Option.bind_some]
    rw [matmulND?_eq (A := []) (B := B) (batch := B) (p := 1) (n := n) (q := q) (by simp) hb
      (broadcastShapes_nil_left B)]
    simp only [Option.bind_some]
    exact reshape?_eraseIdx_eq (by rw [shape_matmulCore])
  · rename_i _ _ _ _ hne
    exact (hne n ha).elim
  · rename_i _ _ hne _ _
    exact (hne n ha).elim

/-- The shape of `matmul?` of a vector and a stack of matrices of shape `B ++ [n, q]`:
`B ++ [q]`. -/
theorem shape_matmul?_vector_left [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n q : Nat}
    {B : Shape} (h : a.matmul? b = some c) (ha : a.shape = [n]) (hb : b.shape = B ++ [n, q]) :
    c.shape = B ++ [q] := by
  rw [matmul?_vector_left_eq ha hb] at h
  rw [← Option.some.inj h]
  rfl

/-- The entries of `matmul?` of a vector `a` of length `n` and a stack of matrices `b` of shape
`B ++ [n, q]`: the entry at `J ++ [l]` is `a[[0]] * b[J ++ [0, l]] + ⋯ + a[[n-1]] * b[J ++ [n-1, l]]`,
accumulated from `0` from left to right. -/
theorem getElem_matmul?_vector_left [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n q : Nat}
    {B : Shape} (h : a.matmul? b = some c) (ha : a.shape = [n]) (hb : b.shape = B ++ [n, q])
    {J : List Nat} {l : Nat} (hJ : InBounds (J ++ [l]) c.shape) :
    c[J ++ [l]] = Fin.foldl n (fun acc k =>
      acc + a[[k.val]]'(by rw [ha]; exact ⟨k.isLt, trivial⟩) *
        b[J ++ [k.val, l]]'(by
          have hJ' : InBounds (J ++ [l]) (B ++ [q]) := shape_matmul?_vector_left h ha hb ▸ hJ
          have hl : J.length = B.length := by have := hJ'.length_eq; simp at this; lia
          rw [hb]
          exact inBounds_append (hJ'.append_left hl) ⟨k.isLt, (hJ'.append_right hl).1, trivial⟩))
      0 := by
  have hJ' : InBounds (J ++ [l]) (B ++ [q]) := shape_matmul?_vector_left h ha hb ▸ hJ
  have hl : J.length = B.length := by have := hJ'.length_eq; simp at this; lia
  have hJB := hJ'.append_left hl
  have hlq : l < q := (hJ'.append_right hl).1
  rw [matmul?_vector_left_eq ha hb] at h
  have e := Option.some.inj h
  subst e
  rw [getElem_reshape]
  have hidx : unflattenIndex (B ++ [1, q]) (flatIndex (B ++ [q]) (J ++ [l])) = J ++ [0, l] := by
    rw [flatIndex_append_singleton hl,
      show flatIndex B J * q + l = flatIndex (B ++ [1, q]) (J ++ [0, l]) by
        rw [flatIndex_append_pair hl]; simp]
    exact unflattenIndex_flatIndex (inBounds_append hJB ⟨by decide, hlq, trivial⟩)
  rw [getElem_congr (j := J ++ [0, l]) (by rw [shape_matmulCore]; exact hidx),
    getElem_matmulCore]
  congr 1
  funext acc k
  congr 2
  · rw [getElem_reshape]
    apply getElem_congr
    rw [ha]
    simp [matmulLeftIndex, broadcastIndex, broadcastIndexAux, ← hl]
  · apply getElem_congr
    simp [matmulRightIndex, ← hl, broadcastIndex_self hJB]

/-- `matmul?` of a stack of matrices of shape `A ++ [p, n]` and a vector of length `n'` succeeds
exactly when `n' = n`. -/
theorem isSome_matmul?_vector_right_iff [Add α] [Mul α] [Zero α] {a b : NDArray α} {p n n' : Nat}
    {A : Shape} (ha : a.shape = A ++ [p, n]) (hb : b.shape = [n']) :
    (a.matmul? b).isSome ↔ n' = n := by
  have hr : b.reshape? [(n' : Int), 1] = some (b.reshape [n', 1] (by rw [hb]; simp)) :=
    reshape?_pair b n' 1 (by rw [hb]; simp)
  unfold matmul?
  split
  · rename_i n0 n0' ha0 hb0
    rw [ha] at ha0
    have := congrArg List.length ha0
    simp at this
  · rename_i n0 ha0 hb0
    rw [ha] at ha0
    have := congrArg List.length ha0
    simp at this
  · rename_i _ _ n0' hb0 _
    rw [hb] at hb0
    cases hb0
    simp only [hr, Option.bind_eq_bind, Option.bind_some]
    by_cases hn : n' = n
    · subst hn
      rw [matmulND?_eq (A := A) (B := []) (batch := A) (p := p) (n := n') (q := 1) ha (by simp)
        (broadcastShapes_nil_right A)]
      simp only [Option.bind_some, iff_true]
      rw [reshape?_dropLast_eq (by rw [shape_matmulCore])]
      rfl
    · rw [matmulND?_eq_none_of_ne (A := A) (B := []) (p := p) (n := n) (n' := n') (q := 1)
        ha (by simp) hn]
      simp [hn]
  · rename_i _ _ _ hne _
    exact (hne n' hb).elim

/-- `matmul?` of a stack of matrices of shape `A ++ [p, n]` and a vector of length `n`: the product
of each matrix by the column vector, with the axis of the column removed. -/
theorem matmul?_vector_right_eq [Add α] [Mul α] [Zero α] {a b : NDArray α} {p n : Nat} {A : Shape}
    (ha : a.shape = A ++ [p, n]) (hb : b.shape = [n]) :
    a.matmul? b = some ((matmulCore a (b.reshape [n, 1] (by rw [hb]; simp)) A [] A p n 1 ha
      (by simp) (broadcastShapes_nil_right A)).reshape (A ++ [p]) (by simp [size_append])) := by
  have hr : b.reshape? [(n : Int), 1] = some (b.reshape [n, 1] (by rw [hb]; simp)) :=
    reshape?_pair b n 1 (by rw [hb]; simp)
  unfold matmul?
  split
  · rename_i n0 n0' ha0 hb0
    rw [ha] at ha0
    have := congrArg List.length ha0
    simp at this
  · rename_i n0 ha0 hb0
    rw [ha] at ha0
    have := congrArg List.length ha0
    simp at this
  · rename_i _ _ n0' hb0 _
    rw [hb] at hb0
    cases hb0
    simp only [hr, Option.bind_eq_bind, Option.bind_some]
    rw [matmulND?_eq (A := A) (B := []) (batch := A) (p := p) (n := n) (q := 1) ha (by simp)
      (broadcastShapes_nil_right A)]
    simp only [Option.bind_some]
    exact reshape?_dropLast_eq (by rw [shape_matmulCore])
  · rename_i _ _ _ hne _
    exact (hne n hb).elim

/-- The shape of `matmul?` of a stack of matrices of shape `A ++ [p, n]` and a vector: `A ++ [p]`. -/
theorem shape_matmul?_vector_right [Add α] [Mul α] [Zero α] {a b c : NDArray α} {p n : Nat}
    {A : Shape} (h : a.matmul? b = some c) (ha : a.shape = A ++ [p, n]) (hb : b.shape = [n]) :
    c.shape = A ++ [p] := by
  rw [matmul?_vector_right_eq ha hb] at h
  rw [← Option.some.inj h]
  rfl

/-- The entries of `matmul?` of a stack of matrices `a` of shape `A ++ [p, n]` and a vector `b` of
length `n`: the entry at `I ++ [i]` is `a[I ++ [i, 0]] * b[[0]] + ⋯ + a[I ++ [i, n-1]] * b[[n-1]]`,
accumulated from `0` from left to right. -/
theorem getElem_matmul?_vector_right [Add α] [Mul α] [Zero α] {a b c : NDArray α} {p n : Nat}
    {A : Shape} (h : a.matmul? b = some c) (ha : a.shape = A ++ [p, n]) (hb : b.shape = [n])
    {I : List Nat} {i : Nat} (hI : InBounds (I ++ [i]) c.shape) :
    c[I ++ [i]] = Fin.foldl n (fun acc k =>
      acc + a[I ++ [i, k.val]]'(by
          have hI' : InBounds (I ++ [i]) (A ++ [p]) := shape_matmul?_vector_right h ha hb ▸ hI
          have hl : I.length = A.length := by have := hI'.length_eq; simp at this; lia
          rw [ha]
          exact inBounds_append (hI'.append_left hl) ⟨(hI'.append_right hl).1, k.isLt, trivial⟩) *
        b[[k.val]]'(by rw [hb]; exact ⟨k.isLt, trivial⟩)) 0 := by
  have hI' : InBounds (I ++ [i]) (A ++ [p]) := shape_matmul?_vector_right h ha hb ▸ hI
  have hl : I.length = A.length := by have := hI'.length_eq; simp at this; lia
  have hIA := hI'.append_left hl
  have hip : i < p := (hI'.append_right hl).1
  rw [matmul?_vector_right_eq ha hb] at h
  have e := Option.some.inj h
  subst e
  rw [getElem_reshape]
  have hidx : unflattenIndex (A ++ [p, 1]) (flatIndex (A ++ [p]) (I ++ [i])) = I ++ [i, 0] := by
    rw [flatIndex_append_singleton hl,
      show flatIndex A I * p + i = flatIndex (A ++ [p, 1]) (I ++ [i, 0]) by
        rw [flatIndex_append_pair hl]; simp]
    exact unflattenIndex_flatIndex (inBounds_append hIA ⟨hip, by decide, trivial⟩)
  rw [getElem_congr (j := I ++ [i, 0]) (by rw [shape_matmulCore]; exact hidx),
    getElem_matmulCore]
  congr 1
  funext acc k
  congr 2
  · apply getElem_congr
    simp [matmulLeftIndex, ← hl, broadcastIndex_self hIA]
  · rw [getElem_reshape]
    apply getElem_congr
    rw [hb]
    simp [matmulRightIndex, broadcastIndex, broadcastIndexAux, ← hl]

/-- `matmul?` of two vectors succeeds exactly when they have the same length. -/
theorem isSome_matmul?_vector_iff [Add α] [Mul α] [Zero α] {a b : NDArray α} {n n' : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n']) : (a.matmul? b).isSome ↔ n' = n := by
  have hra : a.reshape? [1, (n : Int)] = some (a.reshape [1, n] (by rw [ha]; simp)) :=
    reshape?_pair a 1 n (by rw [ha]; simp)
  have hrb : b.reshape? [(n' : Int), 1] = some (b.reshape [n', 1] (by rw [hb]; simp)) :=
    reshape?_pair b n' 1 (by rw [hb]; simp)
  unfold matmul?
  split
  · rename_i n0 n0' ha0 hb0
    rw [ha] at ha0
    rw [hb] at hb0
    cases ha0; cases hb0
    simp only [hra, hrb, Option.bind_eq_bind, Option.bind_some]
    by_cases hn : n' = n
    · subst hn
      rw [matmulND?_eq (A := []) (B := []) (batch := []) (p := 1) (n := n') (q := 1) (by simp)
        (by simp) (broadcastShapes_self [])]
      simp only [Option.bind_some, iff_true]
      rw [show ([] : List Int) = ([] : Shape).map Int.ofNat from rfl,
        reshape?_map_ofNat _ _ (by simp)]
      rfl
    · rw [matmulND?_eq_none_of_ne (A := []) (B := []) (p := 1) (n := n) (n' := n') (q := 1)
        (by simp) (by simp) hn]
      simp [hn]
  · rename_i _ _ _ _ hne
    exact (hne n' hb).elim
  · rename_i _ _ _ _ hne
    exact (hne n ha).elim
  · rename_i _ _ hne _ _
    exact (hne n ha).elim

/-- `matmul?` of two vectors of the same length `n`: the product of the row vector by the column
vector, reshaped to a 0-dimensional array. -/
theorem matmul?_vector_eq [Add α] [Mul α] [Zero α] {a b : NDArray α} {n : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n]) :
    a.matmul? b = some ((matmulCore (a.reshape [1, n] (by rw [ha]; simp))
      (b.reshape [n, 1] (by rw [hb]; simp)) [] [] [] 1 n 1 (by simp) (by simp)
      (broadcastShapes_self [])).reshape [] (by simp)) := by
  have hra : a.reshape? [1, (n : Int)] = some (a.reshape [1, n] (by rw [ha]; simp)) :=
    reshape?_pair a 1 n (by rw [ha]; simp)
  have hrb : b.reshape? [(n : Int), 1] = some (b.reshape [n, 1] (by rw [hb]; simp)) :=
    reshape?_pair b n 1 (by rw [hb]; simp)
  unfold matmul?
  split
  · rename_i n0 n0' ha0 hb0
    rw [ha] at ha0
    rw [hb] at hb0
    cases ha0; cases hb0
    simp only [hra, hrb, Option.bind_eq_bind, Option.bind_some]
    rw [matmulND?_eq (A := []) (B := []) (batch := []) (p := 1) (n := n) (q := 1) (by simp)
      (by simp) (broadcastShapes_self [])]
    simp only [Option.bind_some]
    exact reshape?_map_ofNat _ [] (by simp)
  · rename_i _ _ _ _ hne
    exact (hne n hb).elim
  · rename_i _ _ _ _ hne
    exact (hne n ha).elim
  · rename_i _ _ hne _ _
    exact (hne n ha).elim

/-- The shape of `matmul?` of two vectors: a 0-dimensional array. -/
theorem shape_matmul?_vector [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n : Nat}
    (h : a.matmul? b = some c) (ha : a.shape = [n]) (hb : b.shape = [n]) : c.shape = [] := by
  rw [matmul?_vector_eq ha hb] at h
  rw [← Option.some.inj h]
  rfl

/-- `matmul?` of two vectors of the same length `n`: the 0-dimensional array of
`a[[0]] * b[[0]] + ⋯ + a[[n-1]] * b[[n-1]]`, accumulated from `0` from left to right. -/
theorem getElem_matmul?_vector [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n : Nat}
    (h : a.matmul? b = some c) (ha : a.shape = [n]) (hb : b.shape = [n])
    (hc : InBounds [] c.shape) :
    c[([] : List Nat)] = Fin.foldl n (fun acc k =>
      acc + a[[k.val]]'(by rw [ha]; exact ⟨k.isLt, trivial⟩) *
        b[[k.val]]'(by rw [hb]; exact ⟨k.isLt, trivial⟩)) 0 := by
  rw [matmul?_vector_eq ha hb] at h
  have e' := Option.some.inj h
  subst e'
  rw [getElem_reshape, getElem_congr (j := [0, 0]) (by rw [shape_matmulCore]; rfl),
    getElem_matmulCore]
  congr 1
  funext acc k
  congr 2
  · rw [getElem_reshape]
    apply getElem_congr
    rw [ha]
    simp [matmulLeftIndex, broadcastIndex, broadcastIndexAux]
  · rw [getElem_reshape]
    apply getElem_congr
    rw [hb]
    simp [matmulRightIndex, broadcastIndex, broadcastIndexAux]

theorem matmulND?_eq_none_of_lt_two [Add α] [Mul α] [Zero α] {a b : NDArray α}
    (h : a.ndim < 2 ∨ b.ndim < 2) : matmulND? a b = none := by
  unfold matmulND?
  split
  · rename_i A p n B n' q ha hb
    have ha' := congrArg List.length (eq_of_splitLast2? ha)
    have hb' := congrArg List.length (eq_of_splitLast2? hb)
    simp only [ndim] at h
    simp at ha' hb'
    lia
  · rfl

/-- `matmul?` fails when a factor is 0-dimensional. -/
theorem matmul?_eq_none_of_ndim_eq_zero [Add α] [Mul α] [Zero α] {a b : NDArray α}
    (h : a.ndim = 0 ∨ b.ndim = 0) : a.matmul? b = none := by
  unfold matmul?
  split
  · rename_i n n' ha hb
    simp [ndim, ha, hb] at h
  · rename_i n ha _
    have hb : b.ndim = 0 := by simpa [ndim, ha] using h
    have hb' : ∀ x : NDArray α, matmulND? x b = none :=
      fun x => matmulND?_eq_none_of_lt_two (Or.inr (by lia))
    simp [hb']
  · rename_i _ _ n' hb _
    have ha : a.ndim = 0 := by simpa [ndim, hb] using h
    have ha' : ∀ x : NDArray α, matmulND? a x = none :=
      fun x => matmulND?_eq_none_of_lt_two (Or.inl (by lia))
    simp [ha']
  · exact matmulND?_eq_none_of_lt_two (by lia)

/-! ### Conjugation and `vecdot?` -/

section Conjugate

variable [Conjugate α]

/-- `conjugate` on a real type returns the array itself. -/
theorem conjugate_of_isReal (a : NDArray α) (h : Conjugate.isReal α = true) : a.conjugate = a := by
  simp [conjugate, h]

/-- `conjugate` on a complex type maps `Conjugate.conj` over the entries. -/
theorem conjugate_of_not_isReal (a : NDArray α) (h : Conjugate.isReal α = false) :
    a.conjugate = a.mapSame Conjugate.conj := by
  simp [conjugate, h]

@[simp] theorem shape_conjugate (a : NDArray α) : a.conjugate.shape = a.shape := by
  cases h : Conjugate.isReal α
  · rw [conjugate_of_not_isReal a h, shape_mapSame]
  · rw [conjugate_of_isReal a h]

@[simp] theorem ndim_conjugate (a : NDArray α) : a.conjugate.ndim = a.ndim := by
  simp [ndim]

/-- The entries of `conjugate a` are the conjugates of the entries of `a`. -/
theorem getElem_conjugate (a : NDArray α) (i : List Nat) (h : InBounds i a.conjugate.shape) :
    a.conjugate[i] = Conjugate.conj (a[i]'(by simpa using h)) := by
  cases hr : Conjugate.isReal α
  · rw [getElem_of_eq (conjugate_of_not_isReal a hr), getElem_mapSame]
    rfl
  · rw [getElem_of_eq (conjugate_of_isReal a hr), Conjugate.conj_of_isReal hr]

variable [Add α] [Mul α] [Zero α]

/-- `vecdot?` is `vecdotCore?` on the conjugates of the entries of `a`. -/
theorem vecdot?_eq (a b : NDArray α) (axis : Int) :
    a.vecdot? b axis = a.conjugate.vecdotCore? b axis := by
  rfl

/-- On a real type, `vecdot?` is `vecdotCore?`: the conjugation does nothing. -/
theorem vecdot?_eq_vecdotCore? (a b : NDArray α) (axis : Int) (h : Conjugate.isReal α = true) :
    a.vecdot? b axis = a.vecdotCore? b axis := by
  rw [vecdot?_eq, conjugate_of_isReal a h]

/-- `vecdot?` succeeds exactly when the axis is in range for both arrays, the contracted axes have
the same length, and the other axes broadcast together. -/
theorem isSome_vecdot?_iff (a b : NDArray α) (axis : Int) :
    (a.vecdot? b axis).isSome ↔ ∃ ka kb, normalizeAxis a.ndim axis = some ka ∧
      normalizeAxis b.ndim axis = some kb ∧ a.shape.getD ka 0 = b.shape.getD kb 0 ∧
      (broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb)).isSome := by
  rw [vecdot?_eq, isSome_vecdotCore?_iff, ndim_conjugate, shape_conjugate]

/-- When `vecdot?` succeeds, the contracted axes have the same length. -/
theorem getD_eq_of_vecdot? {a b c : NDArray α} {axis : Int} (h : a.vecdot? b axis = some c)
    {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) : a.shape.getD ka 0 = b.shape.getD kb 0 := by
  rw [vecdot?_eq] at h
  simpa using getD_eq_of_vecdotCore? h (by simpa using hka) hkb

/-- The shape of `vecdot?`: the broadcast of the other axes of `a` and `b`. -/
theorem shape_vecdot? {a b c : NDArray α} {axis : Int} (h : a.vecdot? b axis = some c) {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    {r : Shape} (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) :
    c.shape = r := by
  rw [vecdot?_eq] at h
  exact shape_vecdotCore? h (by simpa using hka) hkb (by simpa using hr)

/-- The entries of `vecdot?`, the contracted axes having `n` entries: the entry at `J` is
`conj a[J'₀] * b[J''₀] + ⋯ + conj a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to right,
where `J'ₖ` is `J` broadcast to the axes of `a` other than `ka`, with `k` inserted at the axis `ka`,
and `J''ₖ` likewise for `b`. As NumPy's `vecdot`, it conjugates the entries of `a`. -/
theorem getElem_vecdot? {a b c : NDArray α} {axis : Int} (h : a.vecdot? b axis = some c)
    {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) (J : List Nat)
    (hJ : InBounds J c.shape) :
    c[J] = Fin.foldl (a.shape.getD ka 0) (fun acc k =>
      acc + Conjugate.conj (a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(
          inBounds_vecdot_left (normalizeAxis_lt hka) hr (shape_vecdot? h hka hkb hr ▸ hJ)
            k.isLt)) *
        b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
          (normalizeAxis_lt hkb) hr (shape_vecdot? h hka hkb hr ▸ hJ)
          (getD_eq_of_vecdot? h hka hkb ▸ k.isLt))) 0 := by
  rw [vecdot?_eq] at h
  cases hc : Conjugate.isReal α
  · rw [conjugate_of_not_isReal a hc] at h
    rw [getElem_vecdotCore? h hka hkb hr J hJ]
    simp only [getElem_mapSame]
    rfl
  · rw [conjugate_of_isReal a hc] at h
    rw [getElem_vecdotCore? h hka hkb hr J hJ]
    simp only [Conjugate.conj_of_isReal hc]

end Conjugate

end NDArray

end Numeric
