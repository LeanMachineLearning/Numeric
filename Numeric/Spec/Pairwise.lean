/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.Pairwise
import all Numeric.Pairwise

/-!
# Properties of `Numeric.Pairwise`

* The equations of `pairwiseSum`: `pairwiseSum_of_lt` (short runs), `pairwiseSum_of_le` (blocks),
  `pairwiseSum_of_gt` (long runs, split in two).
* For an associative and commutative addition with `0` as identity, the sums do not depend on the
  order: `pairwiseSum_eq_foldl` and `sumRuns_eq_foldl` (the left fold from `0`).
* The kernels compute the specification: `pairwiseRange_eq` and `sumRunsRange_eq`.
-/

public section

universe u v

namespace Numeric

/-! ### Equations -/

section Equations

variable {α : Type u} [Add α] [Zero α]

theorem treeSum_eight (r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : α) :
    treeSum [r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇] = ((r₀ + r₁) + (r₂ + r₃)) + ((r₄ + r₅) + (r₆ + r₇)) :=
  rfl

theorem treeSum_four (r₀ r₁ r₂ r₃ : α) : treeSum [r₀, r₁, r₂, r₃] = (r₀ + r₁) + (r₂ + r₃) :=
  rfl

theorem pairwiseSumAux_eq_aux {w : Nat} (hw : 0 < w) (start : α) :
    ∀ (fuel fuel' : Nat) (l : List α), l.length ≤ fuel → l.length ≤ fuel' →
      pairwiseSumAux w start fuel l = pairwiseSumAux w start fuel' l
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, l, h, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by lia)
    subst this
    simp [pairwiseSumAux, hw]
  | _ + 1, 0, l, _, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by lia)
    subst this
    simp [pairwiseSumAux, hw]
  | fuel + 1, fuel' + 1, l, h, h' => by
    simp only [pairwiseSumAux]
    split
    · rfl
    · split
      · rfl
      · rename_i h1 h2
        have := pairwiseSplit_lt hw (Nat.lt_of_not_le h2)
        have := pos_pairwiseSplit hw (Nat.lt_of_not_le h2)
        rw [pairwiseSumAux_eq_aux hw start fuel fuel' (l.take _) (by simp; lia) (by simp; lia),
          pairwiseSumAux_eq_aux hw start fuel fuel' (l.drop _) (by simp; lia) (by simp; lia)]

theorem pairwiseSumAux_eq {w : Nat} (hw : 0 < w) (start : α) {fuel : Nat} {l : List α}
    (h : l.length ≤ fuel) : pairwiseSumAux w start fuel l = pairwiseSum w start l :=
  pairwiseSumAux_eq_aux hw start fuel l.length l h (Nat.le_refl _)

/-- A run of fewer than `w` entries is added in order to `start`. -/
theorem pairwiseSum_of_lt {w : Nat} (start : α) {l : List α} (h : l.length < w) :
    pairwiseSum w start l = l.foldl (· + ·) start := by
  unfold pairwiseSum
  cases hl : l.length with
  | zero => rfl
  | succ n => simp only [pairwiseSumAux, h, ↓reduceIte]

/-- A run of `w` to `16 * w` entries is a block, summed by `w` accumulators. -/
theorem pairwiseSum_of_le {w : Nat} (start : α) {l : List α} (h₁ : w ≤ l.length)
    (h₂ : l.length ≤ 16 * w) (hw : 0 < w) : pairwiseSum w start l = blockSum w l := by
  unfold pairwiseSum
  cases hl : l.length with
  | zero => lia
  | succ n =>
    simp only [pairwiseSumAux, Nat.not_lt.2 h₁, h₂, ↓reduceIte]

/-- A run of more than `16 * w` entries is split in two, at `pairwiseSplit w n`. -/
theorem pairwiseSum_of_gt {w : Nat} (start : α) {l : List α} (h : 16 * w < l.length)
    (hw : 0 < w) :
    pairwiseSum w start l = pairwiseSum w start (l.take (pairwiseSplit w l.length)) +
      pairwiseSum w start (l.drop (pairwiseSplit w l.length)) := by
  have h1 := pairwiseSplit_lt hw h
  have h2 := pos_pairwiseSplit hw h
  conv => lhs; unfold pairwiseSum
  cases hl : l.length with
  | zero => lia
  | succ n =>
    simp only [pairwiseSumAux, ← hl, show ¬ l.length < w by lia, show ¬ l.length ≤ 16 * w by lia,
      ↓reduceIte]
    rw [pairwiseSumAux_eq hw start (by simp; lia), pairwiseSumAux_eq hw start (by simp; lia)]

omit [Add α] [Zero α] in
theorem flatten_chunksAux (n : Nat) : ∀ (fuel : Nat) (l : List α), (chunksAux n fuel l).flatten = l
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => by simp [chunksAux]
  | fuel + 1, x :: l => by
    simp only [chunksAux, List.flatten_cons, flatten_chunksAux n fuel, List.take_append_drop]

omit [Add α] [Zero α] in
/-- The pieces of `chunks n l` make up `l`. -/
@[simp] theorem flatten_chunks (n : Nat) (l : List α) : (chunks n l).flatten = l :=
  flatten_chunksAux n l.length l

end Equations

/-! ### Associative and commutative additions -/

section AssocComm

variable {α : Type u} [Add α] [Zero α]
  (hassoc : ∀ a b c : α, a + b + c = a + (b + c)) (hcomm : ∀ a b : α, a + b = b + a)
  (hzero : ∀ a : α, 0 + a = a)

include hassoc hcomm hzero

theorem foldl_add_eq_add_foldl (l : List α) (s : α) :
    l.foldl (· + ·) s = s + l.foldl (· + ·) 0 := by
  induction l generalizing s with
  | nil => simp only [List.foldl_nil]; rw [hcomm, hzero]
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 + x), hzero, hassoc]

theorem foldl_add_append (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldl (· + ·) 0 = l₁.foldl (· + ·) 0 + l₂.foldl (· + ·) 0 := by
  rw [List.foldl_append, foldl_add_eq_add_foldl hassoc hcomm hzero l₂]

theorem foldl_add_cons (x : α) (l : List α) :
    (x :: l).foldl (· + ·) 0 = x + l.foldl (· + ·) 0 := by
  rw [List.foldl_cons, hzero, foldl_add_eq_add_foldl hassoc hcomm hzero]

theorem foldl_add_addPairs : ∀ l : List α, (addPairs l).foldl (· + ·) 0 = l.foldl (· + ·) 0
  | x :: y :: l => by
    rw [addPairs, foldl_add_cons hassoc hcomm hzero, foldl_add_addPairs l,
      foldl_add_cons hassoc hcomm hzero x, foldl_add_cons hassoc hcomm hzero y, hassoc]
  | [] => rfl
  | [_] => rfl

omit hassoc hcomm hzero [Zero α] in
theorem length_addPairs : ∀ l : List α, (addPairs l).length = (l.length + 1) / 2
  | x :: y :: l => by
    rw [addPairs, List.length_cons, length_addPairs l]
    simp only [List.length_cons]
    lia
  | [] => by simp [addPairs]
  | [_] => by simp [addPairs]

omit hassoc hcomm hzero [Zero α] in
theorem length_repeat_addPairs (l : List α) :
    ∀ k : Nat, (Nat.repeat addPairs k l).length ≤ max 1 (l.length - k)
  | 0 => by simp only [Nat.repeat]; lia
  | k + 1 => by
    have := length_repeat_addPairs l k
    simp only [Nat.repeat]
    rw [length_addPairs]
    lia

theorem treeSum_eq_foldl (l : List α) : treeSum l = l.foldl (· + ·) 0 := by
  have hk : ∀ k, (Nat.repeat addPairs k l).foldl (· + ·) 0 = l.foldl (· + ·) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Nat.repeat]; rw [foldl_add_addPairs hassoc hcomm hzero, ih]
  have hl := length_repeat_addPairs l l.length
  unfold treeSum
  rw [← hk l.length]
  generalize Nat.repeat addPairs l.length l = r at hl
  match r, hl with
  | [], _ => rfl
  | [x], _ => simp [hzero]
  | _ :: _ :: _, hl => simp at hl

theorem foldl_add_zipWith : ∀ (a b : List α), a.length = b.length →
    (List.zipWith (· + ·) a b).foldl (· + ·) 0 = a.foldl (· + ·) 0 + b.foldl (· + ·) 0
  | [], [], _ => by simp [hzero]
  | x :: a, y :: b, h => by
    rw [List.zipWith_cons_cons, foldl_add_cons hassoc hcomm hzero,
      foldl_add_zipWith a b (by simpa using h), foldl_add_cons hassoc hcomm hzero,
      foldl_add_cons hassoc hcomm hzero]
    rw [hassoc, hassoc, ← hassoc y, hcomm y, hassoc]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem foldl_add_addRows (w : Nat) : ∀ (t : Nat) (acc l : List α), acc.length = w →
    w * t ≤ l.length →
    (addRows w t acc l).foldl (· + ·) 0 = acc.foldl (· + ·) 0 + (l.take (w * t)).foldl (· + ·) 0
  | 0, acc, l, _, _ => by simp [addRows, hcomm _ 0, hzero]
  | t + 1, acc, l, hacc, hl => by
    rw [addRows, foldl_add_addRows w t _ _ (by simp; lia) (by simp; rw [Nat.mul_succ] at hl; lia),
      foldl_add_zipWith hassoc hcomm hzero _ _ (by simp; rw [Nat.mul_succ] at hl; lia),
      Nat.mul_succ, Nat.add_comm, List.take_add, foldl_add_append hassoc hcomm hzero, hassoc]

theorem blockSum_eq_foldl {w : Nat} {l : List α} (hw : w ≤ l.length) (hw' : 0 < w) :
    blockSum w l = l.foldl (· + ·) 0 := by
  unfold blockSum
  have hq := Nat.div_mul_le_self l.length w
  have hq' : 1 ≤ l.length / w := (Nat.le_div_iff_mul_le hw').2 (by lia)
  rw [foldl_add_eq_add_foldl hassoc hcomm hzero, treeSum_eq_foldl hassoc hcomm hzero,
    foldl_add_addRows hassoc hcomm hzero w _ _ _ (by simp; lia) (by
      simp only [List.length_drop]
      rw [Nat.mul_sub_one, Nat.mul_comm]
      lia),
    ← foldl_add_append hassoc hcomm hzero, ← List.take_add, ← foldl_add_append hassoc hcomm hzero]
  rw [show w + w * (l.length / w - 1) = l.length / w * w by
    rw [Nat.mul_sub_one, Nat.mul_comm]
    have : w ≤ l.length / w * w := by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right w hq'
    lia, List.take_append_drop]

/-- For an associative and commutative addition with identity `0`, NumPy's pairwise sum from `0`
is the sum in any order, such as the left fold from `0`. -/
theorem pairwiseSum_eq_foldl {w : Nat} (hw : 0 < w) (l : List α) :
    pairwiseSum w 0 l = l.foldl (· + ·) 0 := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    subst h
    by_cases h1 : l.length < w
    · exact pairwiseSum_of_lt 0 h1
    · by_cases h2 : l.length ≤ 16 * w
      · rw [pairwiseSum_of_le 0 (by lia) h2 hw, blockSum_eq_foldl hassoc hcomm hzero (by lia) hw]
      · have := pairwiseSplit_lt hw (Nat.lt_of_not_le h2)
        have := pos_pairwiseSplit hw (Nat.lt_of_not_le h2)
        rw [pairwiseSum_of_gt 0 (Nat.lt_of_not_le h2) hw, ih _ (by simp; lia) _ rfl,
          ih _ (by simp; lia) _ rfl, ← foldl_add_append hassoc hcomm hzero, List.take_append_drop]

/-- For an associative and commutative addition with identity `0`, NumPy's sum of a fiber is the
sum of its entries in any order, such as the left fold from `0`. -/
theorem sumRuns_eq_foldl [PairwiseSumOps α] (hstart : (PairwiseSumOps.start : α) = 0)
    (L B : Nat) (l : List α) : sumRuns L B l = l.foldl (· + ·) 0 := by
  unfold sumRuns
  split
  · rfl
  · have key : ∀ (ps : List (List α)) (s : α), ps.foldl (fun acc p => acc +
        pairwiseSum (PairwiseSumOps.accumulators α) PairwiseSumOps.start p) s =
        s + ps.flatten.foldl (· + ·) 0 := by
      intro ps
      induction ps with
      | nil => intro s; simp [hcomm _ 0, hzero]
      | cons p ps ih =>
        intro s
        rw [List.foldl_cons, ih, hstart, pairwiseSum_eq_foldl hassoc hcomm hzero
          PairwiseSumOps.accumulators_pos, List.flatten_cons, foldl_add_append hassoc hcomm hzero,
          hassoc]
    rw [key, hzero]
    simp [List.flatMap_def, List.flatten_flatten, Function.comp_def, flatten_chunks]

end AssocComm

/-! ### Kernels -/

section Chunks

variable {α : Type u}

theorem chunksAux_eq_map_range {n : Nat} (hn : 0 < n) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ n * (fuel + 1) →
      chunksAux n fuel l = (List.range ((l.length + n - 1) / n)).map
        fun r => (l.drop (r * n)).take n
  | _, [], _ => by
    simp only [List.length_nil, Nat.zero_add]
    rw [Nat.div_eq_of_lt (by lia)]
    cases ‹Nat› <;> rfl
  | 0, x :: l, h => by
    have : ((x :: l).length + n - 1) / n = 1 := by
      rw [Nat.div_eq_iff hn]; simp at h ⊢; lia
    rw [this]
    simp only [chunksAux, List.range_one, List.map_cons, List.map_nil, Nat.zero_mul,
      List.drop_zero]
    rw [List.take_of_length_le (by simp at h ⊢; lia)]
  | fuel + 1, x :: l, h => by
    simp only [chunksAux]
    by_cases hl : (x :: l).length ≤ n
    · rw [List.drop_eq_nil_of_le hl]
      have : ((x :: l).length + n - 1) / n = 1 := by
        rw [Nat.div_eq_iff hn]; simp at hl ⊢; lia
      rw [this]
      cases fuel <;> simp [chunksAux]
    · rw [chunksAux_eq_map_range hn fuel _ (by simp at h ⊢; rw [Nat.mul_succ] at h; lia)]
      have : ((x :: l).length + n - 1) / n = ((List.drop n (x :: l)).length + n - 1) / n + 1 := by
        simp only [List.length_drop]
        rw [← Nat.add_div_right _ hn]
        congr 1
        lia
      rw [this, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, List.drop_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply, List.drop_drop, Nat.succ_mul]
      congr 2
      lia

/-- For `0 < n`, the pieces of `chunks n l` are the `take n` of the `drop (r * n)`, for
`r < ⌈l.length / n⌉`. -/
theorem chunks_eq_map_range {n : Nat} (hn : 0 < n) (l : List α) :
    chunks n l = (List.range ((l.length + n - 1) / n)).map fun r => (l.drop (r * n)).take n :=
  chunksAux_eq_map_range hn _ l (by rw [Nat.mul_succ]; have := Nat.le_mul_of_pos_left l.length hn; lia)

theorem length_le_of_mem_chunks {n : Nat} (hn : 0 < n) {l c : List α} (hc : c ∈ chunks n l) :
    c.length ≤ n := by
  rw [chunks_eq_map_range hn, List.mem_map] at hc
  obtain ⟨r, _, rfl⟩ := hc
  simp only [List.length_take, List.length_drop]
  lia

/-- A list of at most `n` entries is its own piece. -/
theorem chunks_of_length_le {n : Nat} {l : List α} (hl : l ≠ []) (h : l.length ≤ n) :
    chunks n l = [l] := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) h
  rw [chunks_eq_map_range hn]
  have : (l.length + n - 1) / n = 1 := by
    rw [Nat.div_eq_iff hn]; have := List.length_pos_iff.2 hl; lia
  rw [this]
  simp [List.take_of_length_le h]

@[simp] theorem chunks_nil (n : Nat) : chunks n ([] : List α) = [] := rfl

end Chunks

namespace Storage

variable {α : Type u} {β : Type v} [Storage α]

@[simp] theorem length_rangeList (f : α → β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b) :
    (rangeList f b lo n h).length = n := by
  simp [rangeList]

@[simp] theorem getElem_rangeList (f : α → β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b)
    (i : Nat) (hi : i < (rangeList f b lo n h).length) :
    (rangeList f b lo n h)[i] = f ((toArray b)[lo + i]'(by
      rw [← size_eq]; simp at hi; lia)) := by
  simp [rangeList]

theorem take_rangeList (f : α → β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b) (k : Nat) :
    (rangeList f b lo n h).take k = rangeList f b lo (min k n) (by lia) :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp

theorem drop_rangeList (f : α → β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b) {k : Nat}
    (hk : k ≤ n) : (rangeList f b lo n h).drop k = rangeList f b (lo + k) (n - k) (by lia) :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp [Nat.add_assoc]

theorem rangeList_congr (f : α → β) (b : Buf α) {lo lo' n n' : Nat} (e : lo = lo') (e' : n = n')
    (h : lo + n ≤ size b) : rangeList f b lo n h = rangeList f b lo' n' (e ▸ e' ▸ h) := by
  subst e e'; rfl

variable [Add β]

theorem addRange_eq [Zero β] (f : α → β) (init : β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b) :
    addRange f init b lo n h = (rangeList f b lo n h).foldl (· + ·) init := by
  rw [addRange, ufold_eq_fold, rangeList, List.foldl_ofFn_eq_fold]

theorem addRows_take (w : Nat) : ∀ (t : Nat) (acc l : List β),
    addRows w t acc l = addRows w t acc (l.take (w * t))
  | 0, _, _ => rfl
  | t + 1, acc, l => by
    rw [addRows, addRows, addRows_take w t, addRows_take w t _ (List.drop w _),
      List.take_take, List.drop_take, List.take_take, Nat.mul_succ]
    congr 3
    · lia
    · lia

variable [Zero β]

theorem block8Loop_eq (f : α → β) (b : Buf α) (hb : size b < USize.size) (iEnd : USize) :
    ∀ (t : Nat) (i p : USize) (hp : p.toNat + 8 * (iEnd.toNat - i.toNat) ≤ size b)
      (r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : β) (ht : iEnd.toNat - i.toNat = t),
      block8Loop f b hb iEnd i p hp r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ =
        treeSum (addRows 8 t [r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇]
          (rangeList f b p.toNat (8 * t) (by lia)))
  | 0, i, p, hp, r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇, ht => by
    rw [block8Loop]
    have h : ¬ i < iEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
    rfl
  | t + 1, i, p, hp, r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇, ht => by
    rw [block8Loop]
    have h : i < iEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
    have hi : (i + 1).toNat = i.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := iEnd.toNat_lt_size; lia)
    rw [block8Loop_eq f b hb iEnd t (i + 1) (p + 8) _ _ _ _ _ _ _ _ _ (by rw [hi]; lia)]
    have e : ∀ k, k ≤ 8 → (p + OfNat.ofNat k).toNat = p.toNat + k := fun k hk =>
      USize.toNat_add_ofNat_of_lt (by lia)
    rw [addRows, take_rangeList, drop_rangeList _ _ _ _ _ (by lia), rangeList_congr f b (e 8 (by lia)) rfl]
    simp only [show min 8 (8 * (t + 1)) = 8 by lia, show 8 * (t + 1) - 8 = 8 * t by lia]
    congr 2
    simp only [rangeList, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
      List.zipWith_nil_right, uget_eq, get_eq', Fin.val_zero, Fin.val_succ]
    simp only [e 1 (by lia), e 2 (by lia), e 3 (by lia), e 4 (by lia), e 5 (by lia),
      e 6 (by lia), e 7 (by lia), Nat.add_zero]

theorem block4Loop_eq (f : α → β) (b : Buf α) (hb : size b < USize.size) (iEnd : USize) :
    ∀ (t : Nat) (i p : USize) (hp : p.toNat + 4 * (iEnd.toNat - i.toNat) ≤ size b)
      (r₀ r₁ r₂ r₃ : β) (ht : iEnd.toNat - i.toNat = t),
      block4Loop f b hb iEnd i p hp r₀ r₁ r₂ r₃ =
        treeSum (addRows 4 t [r₀, r₁, r₂, r₃] (rangeList f b p.toNat (4 * t) (by lia)))
  | 0, i, p, hp, r₀, r₁, r₂, r₃, ht => by
    rw [block4Loop]
    have h : ¬ i < iEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
    rfl
  | t + 1, i, p, hp, r₀, r₁, r₂, r₃, ht => by
    rw [block4Loop]
    have h : i < iEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
    have hi : (i + 1).toNat = i.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := iEnd.toNat_lt_size; lia)
    rw [block4Loop_eq f b hb iEnd t (i + 1) (p + 4) _ _ _ _ _ (by rw [hi]; lia)]
    have e : ∀ k, k ≤ 4 → (p + OfNat.ofNat k).toNat = p.toNat + k := fun k hk =>
      USize.toNat_add_ofNat_of_lt (by lia)
    rw [addRows, take_rangeList, drop_rangeList _ _ _ _ _ (by lia), rangeList_congr f b (e 4 (by lia)) rfl]
    simp only [show min 4 (4 * (t + 1)) = 4 by lia, show 4 * (t + 1) - 4 = 4 * t by lia]
    congr 2
    simp only [rangeList, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
      List.zipWith_nil_right, uget_eq, get_eq', Fin.val_zero, Fin.val_succ]
    simp only [e 1 (by lia), e 2 (by lia), e 3 (by lia), Nat.add_zero]

omit [Zero β] in
theorem addRangeU_eq (f : α → β) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b) :
    ∀ (t : Nat) (p : USize) (acc : β) (ht : p.toNat + t = pEnd.toNat),
      addRangeU f b pEnd hEnd p acc =
        (rangeList f b p.toNat t (by lia)).foldl (· + ·) acc
  | 0, p, acc, ht => by
    rw [addRangeU]
    have h : ¬ p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
    rfl
  | t + 1, p, acc, ht => by
    rw [addRangeU]
    have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
    have hp : (p + 1).toNat = p.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
    rw [addRangeU_eq f b pEnd hEnd t (p + 1) _ (by rw [hp]; lia)]
    rw [show rangeList f b p.toNat (t + 1) (by lia) =
        f (get b p.toNat (by lia)) :: rangeList f b (p + 1).toNat t (by rw [hp]; lia) by
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      cases i with
      | zero => simp
      | succ i => simp [hp, Nat.add_assoc, Nat.add_comm 1]]
    rw [uget_eq]
    rfl

theorem block8_eq (f : α → β) (b : Buf α) (hb : size b < USize.size) (lo n : USize)
    (h : lo.toNat + n.toNat ≤ size b) (hn : 8 ≤ n.toNat) :
    block8 f b hb lo n h hn = blockSum 8 (rangeList f b lo.toNat n.toNat h) := by
  have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  have hd : (n / 8).toNat = n.toNat / 8 := by rw [USize.toNat_div, h8]
  have hd1 : (n / 8 - 1).toNat = n.toNat / 8 - 1 := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hd, USize.toNat_one]; lia), hd,
      USize.toNat_one]
  have hq := Nat.div_mul_le_self n.toNat 8
  have hq' := Nat.div_add_mod n.toNat 8
  have hm : (n / 8 * 8).toNat = n.toNat / 8 * 8 := by
    rw [USize.toNat_mul, hd, h8, Nat.mod_eq_of_lt (by
      have := n.toNat_lt_size; rw [show 2 ^ System.Platform.numBits = USize.size from rfl]; lia)]
  have hlm : (lo + n / 8 * 8).toNat = lo.toNat + n.toNat / 8 * 8 := by
    rw [USize.toNat_add_of_le_size (N := size b) (by rw [hm]; lia) hb, hm]
  have hln : (lo + n).toNat = lo.toNat + n.toNat := USize.toNat_add_of_le_size h hb
  unfold block8
  dsimp only
  rw [addRangeU_eq f b _ _ (n.toNat % 8) _ _ (by rw [hlm, hln]; lia),
    block8Loop_eq f b hb _ (n.toNat / 8 - 1) _ _ _ _ _ _ _ _ _ _ _ (by
      rw [hd1, USize.toNat_zero]; lia)]
  unfold blockSum
  simp only [length_rangeList]
  rw [drop_rangeList _ _ _ _ _ hq, take_rangeList, drop_rangeList _ _ _ _ _ hn,
    addRows_take 8 (n.toNat / 8 - 1) _ (rangeList f b (lo.toNat + 8) (n.toNat - 8) _),
    take_rangeList]
  congr 1
  · congr 2
    · rw [rangeList_congr f b rfl (show min 8 n.toNat = 8 by lia)]
      have e : ∀ k, k ≤ 8 → (lo + OfNat.ofNat k).toNat = lo.toNat + k := fun k hk =>
        USize.toNat_add_ofNat_of_lt (by lia)
      simp only [rangeList, List.ofFn_succ, List.ofFn_zero, uget_eq, get_eq', Fin.val_zero,
        Fin.val_succ, Nat.add_zero]
      simp only [e 1 (by lia), e 2 (by lia), e 3 (by lia), e 4 (by lia), e 5 (by lia),
        e 6 (by lia), e 7 (by lia)]
    · exact rangeList_congr f b (USize.toNat_add_ofNat_of_lt (by lia)) (by lia) _
  · exact rangeList_congr f b hlm (by lia) _

theorem block4_eq (f : α → β) (b : Buf α) (hb : size b < USize.size) (lo n : USize)
    (h : lo.toNat + n.toNat ≤ size b) (hn : 4 ≤ n.toNat) :
    block4 f b hb lo n h hn = blockSum 4 (rangeList f b lo.toNat n.toNat h) := by
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  have hd : (n / 4).toNat = n.toNat / 4 := by rw [USize.toNat_div, h4]
  have hd1 : (n / 4 - 1).toNat = n.toNat / 4 - 1 := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hd, USize.toNat_one]; lia), hd,
      USize.toNat_one]
  have hq := Nat.div_mul_le_self n.toNat 4
  have hq' := Nat.div_add_mod n.toNat 4
  have hm : (n / 4 * 4).toNat = n.toNat / 4 * 4 := by
    rw [USize.toNat_mul, hd, h4, Nat.mod_eq_of_lt (by
      have := n.toNat_lt_size; rw [show 2 ^ System.Platform.numBits = USize.size from rfl]; lia)]
  have hlm : (lo + n / 4 * 4).toNat = lo.toNat + n.toNat / 4 * 4 := by
    rw [USize.toNat_add_of_le_size (N := size b) (by rw [hm]; lia) hb, hm]
  have hln : (lo + n).toNat = lo.toNat + n.toNat := USize.toNat_add_of_le_size h hb
  unfold block4
  dsimp only
  rw [addRangeU_eq f b _ _ (n.toNat % 4) _ _ (by rw [hlm, hln]; lia),
    block4Loop_eq f b hb _ (n.toNat / 4 - 1) _ _ _ _ _ _ _ (by
      rw [hd1, USize.toNat_zero]; lia)]
  unfold blockSum
  simp only [length_rangeList]
  rw [drop_rangeList _ _ _ _ _ hq, take_rangeList, drop_rangeList _ _ _ _ _ hn,
    addRows_take 4 (n.toNat / 4 - 1) _ (rangeList f b (lo.toNat + 4) (n.toNat - 4) _),
    take_rangeList]
  congr 1
  · congr 2
    · rw [rangeList_congr f b rfl (show min 4 n.toNat = 4 by lia)]
      have e : ∀ k, k ≤ 4 → (lo + OfNat.ofNat k).toNat = lo.toNat + k := fun k hk =>
        USize.toNat_add_ofNat_of_lt (by lia)
      simp only [rangeList, List.ofFn_succ, List.ofFn_zero, uget_eq, get_eq', Fin.val_zero,
        Fin.val_succ, Nat.add_zero]
      simp only [e 1 (by lia), e 2 (by lia), e 3 (by lia)]
    · exact rangeList_congr f b (USize.toNat_add_ofNat_of_lt (by lia)) (by lia) _
  · exact rangeList_congr f b hlm (by lia) _

/-- `pairwise8` computes `pairwiseSum 8 start` of the entries of a range of a buffer. -/
theorem pairwise8_eq (f : α → β) (start : β) (b : Buf α) (hb : size b < USize.size) :
    ∀ (t : Nat) (lo n : USize) (h : lo.toNat + n.toNat ≤ size b), n.toNat = t →
      pairwise8 f start b hb lo n h = pairwiseSum 8 start (rangeList f b lo.toNat n.toNat h) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro lo n h ht
    have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt_two_pow (by decide)
    have h128 : (128 : USize).toNat = 128 := USize.toNat_ofNat_of_lt_two_pow (by decide)
    rw [pairwise8]
    split
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h8] at hlt
      rw [addRangeU_eq f b _ _ n.toNat _ _ (USize.toNat_add_of_le_size h hb).symm,
        pairwiseSum_of_lt _ (by simpa using hlt)]
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h8] at hlt
      split
      · rename_i hle
        rw [USize.le_iff_toNat_le, h128] at hle
        rw [block8_eq, pairwiseSum_of_le _ (by simp; lia) (by simpa using hle) (by decide)]
      · rename_i hle
        rw [USize.le_iff_toNat_le, h128] at hle
        have hk := USize.toNat_split (n := n) (w := 8) (w₂ := 16) (by decide) rfl
        have hgt : 16 * 8 < n.toNat := by lia
        have h1 := pairwiseSplit_lt (by decide) hgt
        have h2 := pos_pairwiseSplit (by decide) hgt
        have hsub : (n - 8 * (n / 16)).toNat = n.toNat - pairwiseSplit 8 n.toNat := by
          rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hk]; lia), hk]
        dsimp only
        rw [ih _ (by rw [← ht, hk]; lia) _ _ _ rfl, ih _ (by rw [← ht, hsub]; lia) _ _ _ rfl,
          pairwiseSum_of_gt (l := rangeList f b lo.toNat n.toNat h) _ (by simp; lia) (by decide),
          take_rangeList, drop_rangeList _ _ _ _ _ (by simp; lia)]
        simp only [length_rangeList]
        congr 2
        · refine rangeList_congr f b rfl ?_ _
          rw [hk]; lia
        · refine rangeList_congr f b ?_ hsub _
          rw [USize.toNat_add_of_le_size (N := size b) (by rw [hk]; lia) hb, hk]

/-- `pairwise4` computes `pairwiseSum 4 start` of the entries of a range of a buffer. -/
theorem pairwise4_eq (f : α → β) (start : β) (b : Buf α) (hb : size b < USize.size) :
    ∀ (t : Nat) (lo n : USize) (h : lo.toNat + n.toNat ≤ size b), n.toNat = t →
      pairwise4 f start b hb lo n h = pairwiseSum 4 start (rangeList f b lo.toNat n.toNat h) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro lo n h ht
    have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_two_pow (by decide)
    have h64 : (64 : USize).toNat = 64 := USize.toNat_ofNat_of_lt_two_pow (by decide)
    rw [pairwise4]
    split
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h4] at hlt
      rw [addRangeU_eq f b _ _ n.toNat _ _ (USize.toNat_add_of_le_size h hb).symm,
        pairwiseSum_of_lt _ (by simpa using hlt)]
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h4] at hlt
      split
      · rename_i hle
        rw [USize.le_iff_toNat_le, h64] at hle
        rw [block4_eq, pairwiseSum_of_le _ (by simp; lia) (by simpa using hle) (by decide)]
      · rename_i hle
        rw [USize.le_iff_toNat_le, h64] at hle
        have hk := USize.toNat_split (n := n) (w := 4) (w₂ := 8) (by decide) rfl
        have hgt : 16 * 4 < n.toNat := by lia
        have h1 := pairwiseSplit_lt (by decide) hgt
        have h2 := pos_pairwiseSplit (by decide) hgt
        have hsub : (n - 4 * (n / 8)).toNat = n.toNat - pairwiseSplit 4 n.toNat := by
          rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hk]; lia), hk]
        dsimp only
        rw [ih _ (by rw [← ht, hk]; lia) _ _ _ rfl, ih _ (by rw [← ht, hsub]; lia) _ _ _ rfl,
          pairwiseSum_of_gt (l := rangeList f b lo.toNat n.toNat h) _ (by simp; lia) (by decide),
          take_rangeList, drop_rangeList _ _ _ _ _ (by simp; lia)]
        simp only [length_rangeList]
        congr 2
        · refine rangeList_congr f b rfl ?_ _
          rw [hk]; lia
        · refine rangeList_congr f b ?_ hsub _
          rw [USize.toNat_add_of_le_size (N := size b) (by rw [hk]; lia) hb, hk]

variable [PairwiseSumOps β]

/-- `pairwiseRange` computes NumPy's pairwise sum of the entries of a range of a buffer. -/
theorem pairwiseRange_eq (f : α → β) (b : Buf α) (n lo : Nat) (h : lo + n ≤ size b) :
    pairwiseRange f b lo n h = pairwiseSum (PairwiseSumOps.accumulators β) PairwiseSumOps.start
      (rangeList f b lo n h) := by
  unfold pairwiseRange
  split
  · rename_i hb
    have e : ∀ k, k ≤ size b → k.toUSize.toNat = k := fun k hk =>
      USize.toNat_ofNat_of_lt' (by lia)
    split
    · rename_i hw
      rw [pairwise8_eq f _ b hb _ _ _ _ rfl, hw]
      exact congrArg _ (rangeList_congr f b (e lo (by lia)) (e n (by lia)) _)
    · split
      · rename_i hw
        rw [pairwise4_eq f _ b hb _ _ _ _ rfl, hw]
        exact congrArg _ (rangeList_congr f b (e lo (by lia)) (e n (by lia)) _)
      · rfl
  · rfl

theorem addPieces_eq (B : Nat) (hB : 0 < B) (f : α → β) (b : Buf α) (lo len : Nat)
    (h : lo + len ≤ size b) (acc : β) :
    addPieces B f b lo len h acc = (chunks B (rangeList f b lo len h)).foldl
      (fun acc p => acc + pairwiseSum (PairwiseSumOps.accumulators β) PairwiseSumOps.start p) acc := by
  rw [addPieces, ufold_eq_fold, chunks_eq_map_range hB, List.foldl_map, List.foldl_range_eq_fold]
  rw [length_rangeList]
  congr 1
  funext s hs acc
  rw [pairwiseRange_eq, drop_rangeList _ _ _ _ _ (by
      have := Nat.mul_lt_of_lt_div_add_sub hs; generalize s * B = y at *; lia), take_rangeList]

/-- `sumRunsRange` computes NumPy's sum of the entries of a range of a buffer, as a fiber. -/
theorem sumRunsRange_eq (L B : Nat) (hB : 1 < L → 0 < B) (f : α → β) (b : Buf α) (lo n : Nat)
    (h : lo + n ≤ size b) : sumRunsRange L B f b lo n h = sumRuns L B (rangeList f b lo n h) := by
  unfold sumRunsRange sumRuns
  split
  · exact addRange_eq ..
  · rename_i hL
    rw [ufold_eq_fold, List.foldl_flatMap, chunks_eq_map_range (by lia), List.foldl_map,
      List.foldl_range_eq_fold]
    rw [length_rangeList]
    congr 1
    funext r hr acc
    rw [addPieces_eq B (hB (by lia)), drop_rangeList _ _ _ _ _ (by
      have := Nat.mul_lt_of_lt_div_add_sub hr; generalize r * L = y at *; lia), take_rangeList]

end Storage

end Numeric
