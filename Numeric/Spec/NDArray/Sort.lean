/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sort
import all Numeric.NDArray.Sort
public import Numeric.Spec.NDArray.Join
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Sort`

The theorems about the definitions of `Numeric.NDArray.Sort`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Sort`.

* `lane_sortBy`, `lane_argsortBy`: every lane of `sortBy le` is the lane of the input sorted by
  `List.mergeSort le`, and every lane of `argsortBy le` lists the positions in that order;
  `getElem_sortBy`, `getElem_argsortBy` give the entries.
* `lane_sortBy_perm`, `lane_argsortBy_perm`: the lanes are permutations of the input lanes and of
  the positions.
* `getElem_sortBy_eq`: `sort a = take_along_axis a (argsort a)`.
* `pairwise_lane_sortBy`, `sublist_lane_argsortBy`: for a transitive and total `le`, every lane is
  sorted and `argsort` is stable.
* `pairwise_lane_sort`, `sublist_lane_argsort`: the same for NumPy's orders, for every
  `LawfulSortOrder`: the integer types, `Bool`, `Float` and `Float32`.
* `pairwise_lane_sort_float`, `pairwise_lane_sort_float32`: for floats, every lane of `sort` has its
  numbers in order (ascending or descending), followed by its NaNs.
* `sort?_eq`, `argsort?_eq`, `sort?_none`: `sort?` and `argsort?` succeed along a valid axis.
-/

public section


universe u v

namespace Numeric

open Shape

namespace SortOrder

variable {α : Type u}

/-- In NumPy's ascending order on floats, `x` comes before `y` when `y` is NaN, or `x` is a number
`≤ y`. -/
theorem ofFloat_le_iff [LE α] [DecidableLE α] (isNaN : α → Bool) (x y : α) :
    (SortOrder.ofFloat α isNaN).le x y = true ↔ isNaN y = true ∨ (isNaN x = false ∧ x ≤ y) := by
  show (if isNaN x then isNaN y else isNaN y || decide (x ≤ y)) = true ↔ _
  cases isNaN x <;> cases isNaN y <;> simp

/-- In NumPy's descending order on floats, `x` comes before `y` when `y` is NaN, or `x` is a number
`≥ y`. -/
theorem ofFloat_ge_iff [LE α] [DecidableLE α] (isNaN : α → Bool) (x y : α) :
    (SortOrder.ofFloat α isNaN).ge x y = true ↔ isNaN y = true ∨ (isNaN x = false ∧ y ≤ x) := by
  show (if isNaN x then isNaN y else isNaN y || decide (y ≤ x)) = true ↔ _
  cases isNaN x <;> cases isNaN y <;> simp

end SortOrder

namespace LawfulSortOrder

variable {α : Type u} [SortOrder α] [LawfulSortOrder α]

theorem cmp_trans (descending : Bool) :
    ∀ a b c : α, SortOrder.cmp descending a b → SortOrder.cmp descending b c →
      SortOrder.cmp descending a c := by
  cases descending
  · exact le_trans
  · exact ge_trans

theorem cmp_total (descending : Bool) :
    ∀ a b : α, SortOrder.cmp descending a b || SortOrder.cmp descending b a := by
  cases descending
  · exact le_total
  · exact ge_total

end LawfulSortOrder

section Lists

variable {α : Type u} (le : α → α → Bool) (l : List α)

theorem map_fst_mergeSort_zipIdx :
    (l.zipIdx.mergeSort fun p q => le p.1 q.1).map (·.1) = l.mergeSort le := by
  rw [List.map_mergeSort (s := le) (fun _ _ _ _ => rfl), List.zipIdx_map_fst]

/-- The positions given by `argsortList` are a permutation of the positions of `l`. -/
theorem argsortList_perm : (argsortList le l).Perm (List.range l.length) := by
  unfold argsortList
  have := (List.mergeSort_perm l.zipIdx fun p q => le p.1 q.1).map (·.2)
  rw [List.zipIdx_map_snd, List.range'_eq_map_range] at this
  simpa using this

theorem argsortList_lt {k : Nat} (hk : k < (argsortList le l).length) :
    (argsortList le l)[k] < l.length := by
  have := (argsortList_perm le l).subset (List.getElem_mem hk)
  simpa using this

theorem getElem_snd_of_mem_zipIdx {l : List α} {p : α × Nat} (h : p ∈ l.zipIdx) :
    ∃ hp : p.2 < l.length, l[p.2] = p.1 := by
  obtain ⟨x, i⟩ := p
  exact ⟨(List.mem_zipIdx' h).1, (List.mem_zipIdx' h).2.symm⟩

/-- The entry of `l` at the `k`-th position given by `argsortList` is the `k`-th entry of the sorted
list. -/
theorem getElem_getElem_argsortList {k : Nat} (hk : k < (argsortList le l).length) :
    l[(argsortList le l)[k]]'(argsortList_lt le l hk) = (l.mergeSort le)[k]'(by simpa using hk) := by
  have hk' : k < (l.zipIdx.mergeSort fun p q => le p.1 q.1).length := by simpa using hk
  obtain ⟨_, h⟩ := getElem_snd_of_mem_zipIdx (List.mem_mergeSort.1 (List.getElem_mem hk'))
  simp only [argsortList, List.getElem_map]
  rw [h]
  simp only [← map_fst_mergeSort_zipIdx le l, List.getElem_map]

/-- Two entries of a list, in order, form a sublist. -/
theorem pair_sublist {β : Type v} (l : List β) {p q : Nat} (hpq : p < q) (hq : q < l.length) :
    [l[p], l[q]].Sublist l := by
  have hp : l[p] ∈ l.take q := List.mem_take_iff_getElem.2 ⟨p, by grind, rfl⟩
  have h2 : [l[q]].Sublist (l.drop q) := by
    rw [List.drop_eq_getElem_cons hq]; exact (List.nil_sublist _).cons_cons _
  have := (List.singleton_sublist.2 hp).append h2
  simpa [List.take_append_drop] using this

/-- `argsortList` is stable: when `p < q` and `l[p]` comes before `l[q]` for `le` (for instance,
when they compare as equal), position `p` comes before position `q`. -/
theorem sublist_argsortList (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) {p q : Nat} (hpq : p < q) (hq : q < l.length)
    (h : le (l[p]'(by lia)) l[q]) : [p, q].Sublist (argsortList le l) := by
  have hsub := pair_sublist l.zipIdx hpq (by simpa using hq)
  have := List.pair_sublist_mergeSort (le := fun p q : α × Nat => le p.1 q.1)
    (fun a b c hab hbc => trans _ _ _ hab hbc) (fun a b => total _ _) (by simpa using h) hsub
  have := this.map (·.2)
  simpa [argsortList] using this

end Lists

/-! ### Sorting buffers -/

/-- `List.mergeSort` splits a list of at least two entries after its first `(n + 1) / 2` entries. -/
theorem mergeSort_eq_merge_take_drop {α : Type u} (le : α → α → Bool) (l : List α) :
    l.mergeSort le = List.merge ((l.take ((l.length + 1) / 2)).mergeSort le)
      ((l.drop ((l.length + 1) / 2)).mergeSort le) le := by
  conv => lhs; rw [← List.take_append_drop ((l.length + 1) / 2) l]
  exact List.mergeSort_append _ _ (by simp; lia) (by simp; lia)

theorem mergeSort_three {α : Type u} (le : α → α → Bool) (x y z : α) : [x, y, z].mergeSort le =
    if le x y then (if le x z then (if le y z then [x, y, z] else [x, z, y]) else [z, x, y])
    else (if le y z then (if le x z then [y, x, z] else [y, z, x]) else [z, y, x]) := by
  rw [show [x, y, z] = [x, y] ++ [z] from rfl, List.mergeSort_append _ _ (by simp) (by simp),
    List.mergeSort_pair, List.mergeSort_singleton]
  cases hxy : le x y <;> cases hxz : le x z <;> cases hyz : le y z <;> simp [hxz, hyz]

theorem filterMap_congr' {α : Type u} {β : Type v} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Induction on the steps of `Nat.fold`. -/
theorem fold_induction {β : Type v} {n : Nat} (f : (i : Nat) → i < n → β → β) (init : β)
    (P : Nat → β → Prop) (h0 : P 0 init) (hs : ∀ i (h : i < n) x, P i x → P (i + 1) (f i h x)) :
    P n (Nat.fold n f init) := by
  suffices ∀ k (hk : k ≤ n), P k (Nat.fold k (fun i h => f i (by lia)) init) from
    this n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Nat.fold_succ]
    exact hs k (by lia) _ (ih (by lia))

namespace Storage

variable {α : Type u}

/-- The `n` entries of `xs` from position `lo` (fewer at the end of `xs`). -/
@[expose] def seg (xs : Array α) (lo n : Nat) : List α := (xs.toList.drop lo).take n

@[simp] theorem seg_zero (xs : Array α) (lo : Nat) : seg xs lo 0 = [] := by simp [seg]

theorem seg_succ {xs : Array α} {lo : Nat} (h : lo < xs.size) (n : Nat) :
    seg xs lo (n + 1) = xs[lo] :: seg xs (lo + 1) n := by
  simp only [seg]
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

theorem seg_eq_cons {xs : Array α} {lo n m : Nat} (h : lo < xs.size) (hn : n = m + 1) :
    seg xs lo n = xs[lo] :: seg xs (lo + 1) m := by
  subst hn; exact seg_succ h m

theorem seg_take {xs : Array α} {lo n m : Nat} (h : m ≤ n) :
    (seg xs lo n).take m = seg xs lo m := by
  simp only [seg, List.take_take, Nat.min_eq_left h]

theorem seg_drop (xs : Array α) (lo n m : Nat) :
    (seg xs lo n).drop m = seg xs (lo + m) (n - m) := by
  simp only [seg, List.drop_take, List.drop_drop]

theorem length_seg {xs : Array α} {lo n : Nat} (h : lo + n ≤ xs.size) :
    (seg xs lo n).length = n := by
  simp [seg]; lia

theorem getElem?_seg (xs : Array α) (lo n k : Nat) :
    (seg xs lo n)[k]? = if k < n then xs[lo + k]? else none := by
  simp only [seg, List.getElem?_take, List.getElem?_drop, Array.getElem?_toList]

theorem seg_congr {xs ys : Array α} {lo n : Nat}
    (h : ∀ p, lo ≤ p → p < lo + n → xs[p]? = ys[p]?) : seg xs lo n = seg ys lo n := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_seg, getElem?_seg]
  split
  · exact h _ (by lia) (by lia)
  · rfl

theorem seg_add (xs : Array α) (lo m k : Nat) :
    seg xs lo (m + k) = seg xs lo m ++ seg xs (lo + m) k := by
  simp only [seg, List.take_add, List.drop_drop]

/-- Merging after a prefix of the first run that comes before the head `y` of the second run. -/
theorem merge_append_of_le {le : α → α → Bool} {P Q ys : List α} {y : α}
    (h : ∀ x ∈ P, le x y = true) :
    List.merge (P ++ Q) (y :: ys) le = P ++ List.merge Q (y :: ys) le := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [List.cons_append, List.cons_merge_cons_pos _ _ _ (h x List.mem_cons_self),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

/-- The merge of `mergeFrom`, on the models of the buffers: from `C2`, the first half after
position `p` is copied to the scratch space (`C3`) and merged with the second half from position
`p` on (`C4`). When the entries of the first half before `p` come before the first entry of the
second half, this is the merge of the two halves. -/
theorem merge_skip {le : α → α → Bool} {lo n s m p : Nat} {C2 C3 C4 : Array α} (hm : m < n)
    (hn : lo + n ≤ s) (hsz : lo + n ≤ C2.size) (hp1 : lo ≤ p) (hp2 : p ≤ lo + m)
    (hpre : ∀ k, lo ≤ k → k < p → ∀ x y, C2[k]? = some x → C2[lo + m]? = some y → le x y = true)
    (h3f : ∀ q, (q < s ∨ s + (lo + m - p) ≤ q) → C3[q]? = C2[q]?)
    (h3s : seg C3 s (lo + m - p) = seg C2 p (lo + m - p))
    (h4f : ∀ q, (q < p ∨ lo + n ≤ q) → C4[q]? = C3[q]?)
    (h4s : seg C4 p (lo + n - p) =
      List.merge (seg C3 s (s + (lo + m - p) - s)) (seg C3 (lo + m) (lo + n - (lo + m))) le) :
    (∀ q, (q < lo ∨ lo + n ≤ q) → (q < s ∨ s + m ≤ q) → C4[q]? = C2[q]?) ∧
    seg C4 lo n = List.merge (seg C2 lo m) (seg C2 (lo + m) (n - m)) le := by
  refine ⟨fun q hq hs => by rw [h4f q (by lia), h3f q (by lia)], ?_⟩
  rw [show s + (lo + m - p) - s = lo + m - p by lia, show lo + n - (lo + m) = n - m by lia,
    h3s, seg_congr (ys := C2) (fun q _ _ => h3f q (by lia))] at h4s
  have e1 : seg C4 lo n = seg C4 lo (p - lo) ++ seg C4 p (lo + n - p) := by
    have := seg_add C4 lo (p - lo) (lo + n - p)
    rwa [show p - lo + (lo + n - p) = n by lia, show lo + (p - lo) = p by lia] at this
  have e2 : seg C2 lo m = seg C2 lo (p - lo) ++ seg C2 p (lo + m - p) := by
    have := seg_add C2 lo (p - lo) (lo + m - p)
    rwa [show p - lo + (lo + m - p) = m by lia, show lo + (p - lo) = p by lia] at this
  have e3 : seg C4 lo (p - lo) = seg C2 lo (p - lo) :=
    seg_congr fun q _ _ => by rw [h4f q (by lia), h3f q (by lia)]
  have hy : lo + m < C2.size := by lia
  rw [e1, e3, h4s, e2, seg_eq_cons hy (show n - m = (n - m - 1) + 1 by lia),
    merge_append_of_le]
  intro x hx
  obtain ⟨k, hkx⟩ := List.mem_iff_getElem?.1 hx
  rw [getElem?_seg] at hkx
  split at hkx
  · exact hpre (lo + k) (by lia) (by lia) x _ hkx (Array.getElem?_eq_getElem hy)
  · simp at hkx

/-- One step of the merge sort of `sortSeg`, on the models of the buffers: from `B0`, the first half
is sorted (`C1`), then the second half (`C2`), and the halves are merged (`C4`). -/
theorem sortSeg_combine {le : α → α → Bool} {lo n s m k1 k2 : Nat} {B0 C1 C2 C4 : Array α}
    (hm : m = (n + 1) / 2) (h4 : 4 ≤ n) (hn : lo + n ≤ s) (hsz : lo + n ≤ B0.size) (hk1 : k1 ≤ m)
    (hk2 : k2 ≤ m)
    (h1f : ∀ p, (p < lo ∨ lo + m ≤ p) → (p < s ∨ s + k1 ≤ p) → C1[p]? = B0[p]?)
    (h1s : seg C1 lo m = (seg B0 lo m).mergeSort le)
    (h2f : ∀ p, (p < lo + m ∨ lo + m + (n - m) ≤ p) → (p < s ∨ s + k2 ≤ p) → C2[p]? = C1[p]?)
    (h2s : seg C2 (lo + m) (n - m) = (seg C1 (lo + m) (n - m)).mergeSort le)
    (h4f : ∀ p, (p < lo ∨ lo + n ≤ p) → (p < s ∨ s + m ≤ p) → C4[p]? = C2[p]?)
    (h4s : seg C4 lo n = List.merge (seg C2 lo m) (seg C2 (lo + m) (n - m)) le) :
    (∀ p, (p < lo ∨ lo + n ≤ p) → (p < s ∨ s + (n + 1) / 2 ≤ p) → C4[p]? = B0[p]?) ∧
    seg C4 lo n = (seg B0 lo n).mergeSort le := by
  subst hm
  generalize hm : (n + 1) / 2 = m at *
  have hm1 : m ≤ n := by lia
  refine ⟨fun p hp hs => ?_, ?_⟩
  · rw [h4f p hp hs, h2f p (by lia) (by lia), h1f p (by lia) (by lia)]
  · have hl : (seg B0 lo n).length = n := length_seg hsz
    rw [h4s, mergeSort_eq_merge_take_drop le, hl, hm, seg_take hm1, seg_drop, ← h1s]
    congr 1
    · apply seg_congr; intro p _ _; exact h2f p (by lia) (by lia)
    · rw [h2s]
      congr 1
      apply seg_congr; intro p _ _; exact h1f p (by lia) (by lia)

theorem seg_eq_filterMap {xs : Array α} {lo n : Nat} (h : lo + n ≤ xs.size) :
    seg xs lo n = (List.range n).filterMap fun k => xs[lo + k]? := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seg_add, ih (by lia), List.range_succ, List.filterMap_append, seg_eq_cons (by lia) rfl,
      seg_zero]
    simp [Array.getElem?_eq_getElem (show lo + n < xs.size by lia)]

/-- The entries of lane `(q, r)` of a buffer with lanes of length `L` (see `sortLanes`). -/
@[expose] def laneA (xs : Array α) (L inner q r : Nat) : List α :=
  (List.range L).filterMap fun k => xs[lanePos L inner q r k]?

theorem lanePos_one (L q k : Nat) : lanePos L 1 q 0 k = q * L + k := by simp [lanePos]

theorem div_mod_lane {inner q r : Nat} (hr : r < inner) :
    (q * inner + r) / inner = q ∧ (q * inner + r) % inner = r := by
  have hI : 0 < inner := by lia
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hI, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem lane_bound {outer L inner q r : Nat} (hq : q < outer) (hr : r < inner) :
    (q * inner + r) * L + L ≤ outer * inner * L ∧ q * inner + r < outer * inner := by
  have h1 : q * inner + r < outer * inner := by
    have := Nat.mul_le_mul_right inner (Nat.succ_le_of_lt hq); rw [Nat.succ_mul] at this; lia
  refine ⟨?_, h1⟩
  have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h1); rw [Nat.succ_mul] at this; lia

theorem seg_eq_laneA {β : Type v} {b : Array α} {w : Array β} (F : α → β) {L inner p : Nat}
    (hw : p * L + L ≤ w.size)
    (h : ∀ k, k < L → w[p * L + k]? = (b[lanePos L inner (p / inner) (p % inner) k]?).map F) :
    seg w (p * L) L = (laneA b L inner (p / inner) (p % inner)).map F := by
  rw [seg_eq_filterMap hw, laneA, List.map_filterMap]
  apply filterMap_congr'
  intro k hk
  rw [h k (List.mem_range.1 hk)]

/-- The only lane of a buffer of `n` entries, with `outer = inner = 1`, is the whole buffer. -/
theorem laneA_flat {β : Type v} (xs : Array β) {n : Nat} (h : xs.size = n) :
    laneA xs n 1 0 0 = xs.toList := by
  have e : (List.range n).filterMap (fun k => xs[lanePos n 1 0 0 k]?) =
      (List.range n).filterMap (fun k => xs[0 + k]?) := by
    apply filterMap_congr'; intro k _; rw [lanePos_one]; simp
  rw [laneA, e, ← seg_eq_filterMap (by lia)]
  simp [seg, ← h, List.take_of_length_le]

theorem laneA_eq_seg {β : Type v} {out w : Array β} {L inner q r : Nat}
    (hw : (q * inner + r) * L + L ≤ w.size)
    (h : ∀ k, k < L → out[lanePos L inner q r k]? = w[(q * inner + r) * L + k]?) :
    laneA out L inner q r = seg w ((q * inner + r) * L) L := by
  rw [seg_eq_filterMap hw, laneA]
  apply filterMap_congr'
  intro k hk
  exact h k (List.mem_range.1 hk)

variable [Storage α]

theorem toArray_set_getElem? (b : Buf α) (i : Nat) (x : α) (h : i < size b) (p : Nat) :
    (toArray (set b i x h))[p]? = if i = p then some x else (toArray b)[p]? := by
  rw [toArray_set, Array.getElem?_set]

theorem copyLoop_spec {sz : Nat} (src dst stop : Nat) (hstop : stop ≤ sz)
    (hd : dst + (stop - src) ≤ sz) (b : Buf α) (hb : size b = sz)
    (hdisj : stop ≤ dst ∨ dst + (stop - src) ≤ src) :
    (∀ p, (p < dst ∨ dst + (stop - src) ≤ p) →
      (toArray (copyLoop src dst stop hstop hd b hb).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (copyLoop src dst stop hstop hd b hb).1) dst (stop - src) =
      seg (toArray b) src (stop - src) := by
  fun_induction copyLoop src dst stop hstop hd b hb with
  | case1 src dst hd' b hb h ih =>
    obtain ⟨ih1, ih2⟩ := ih (by lia)
    have hcnt : stop - src = (stop - (src + 1)) + 1 := by lia
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [ih1 p (by lia), toArray_set_getElem?]
      simp only [show dst ≠ p by lia, ↓reduceIte]
    · have hs : src < (toArray b).size := by rw [← size_eq]; lia
      have hd2 : dst < (toArray (copyLoop (src + 1) (dst + 1) stop hstop (by lia)
          (set b dst (get b src (by lia)) (by lia)) (by rw [size_set, hb])).1).size := by
        rw [← size_eq, (copyLoop _ _ _ _ _ _ _).2]; lia
      rw [hcnt, seg_succ hs, seg_succ hd2, ih2]
      congr 1
      · have h1 := ih1 dst (by lia)
        rw [toArray_set_getElem?] at h1
        simp only [↓reduceIte] at h1
        rw [Array.getElem?_eq_getElem hd2] at h1
        exact (Option.some.inj h1).trans (get_eq b src _)
      · apply seg_congr
        intro p hp1 hp2
        rw [toArray_set_getElem?]
        simp only [show dst ≠ p by lia, ↓reduceIte]
  | case2 src dst hd' b hb h =>
    exact ⟨fun _ _ => rfl, by rw [show stop - src = 0 by lia]; simp⟩

theorem mergeGo_spec (le : α → α → Bool) (sz el er : Nat) (hel : el ≤ sz) (her : er ≤ sz)
    (pl pr po : Nat) (hpo : po + (el - pl) = pr) (hpl : pl ≤ el) (hpr : pr ≤ er) (b : Buf α)
    (hb : size b = sz) (hdisj : er ≤ pl) :
    (∀ p, (p < po ∨ er ≤ p) →
      (toArray (mergeGo le sz el er hel her pl pr po hpo hpl hpr b hb).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (mergeGo le sz el er hel her pl pr po hpo hpl hpr b hb).1) po (er - po) =
      List.merge (seg (toArray b) pl (el - pl)) (seg (toArray b) pr (er - pr)) le := by
  fun_induction mergeGo le sz el er hel her pl pr po hpo hpl hpr b hb with
  | case1 pl po hpl b hb h1 x hpr h2 y hle ih =>
    obtain ⟨ih1, ih2⟩ := ih (by lia)
    have hsz : size b = (toArray b).size := size_eq b
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [ih1 p (by lia), toArray_set_getElem?]
      simp only [show po ≠ p by lia, ↓reduceIte]
    · have hc : po < (toArray (mergeGo le sz el er hel her (pl + 1) (po + (el - pl)) (po + 1)
          (by lia) (by lia) hpr (set b po x (by lia)) (by rw [size_set, hb])).1).size := by
        rw [← size_eq, (mergeGo _ _ _ _ _ _ _ _ _ _ _ _ _ _).2]; lia
      have hx : (toArray b)[pl]'(by lia) = x := (get_eq b pl _).symm
      have hy : (toArray b)[po + (el - pl)]'(by lia) = y := (get_eq b _ _).symm
      rw [seg_eq_cons hc (show er - po = (er - (po + 1)) + 1 by lia), ih2,
        seg_eq_cons (xs := toArray b) (lo := pl) (by lia)
          (show el - pl = (el - (pl + 1)) + 1 by lia),
        seg_eq_cons (xs := toArray b) (lo := po + (el - pl)) (by lia)
          (show er - (po + (el - pl)) = (er - (po + (el - pl) + 1)) + 1 by lia),
        hx, hy, List.cons_merge_cons_pos _ _ _ hle]
      congr 1
      · have h1 := ih1 po (by lia)
        rw [toArray_set_getElem?] at h1
        simp only [↓reduceIte] at h1
        rw [Array.getElem?_eq_getElem hc] at h1
        exact Option.some.inj h1
      · rw [← hy, ← seg_eq_cons (xs := toArray b) (by lia)
          (show er - (po + (el - pl)) = (er - (po + (el - pl) + 1)) + 1 by lia)]
        congr 1
        all_goals
          apply seg_congr
          intro p _ _
          rw [toArray_set_getElem?]
          simp only [show po ≠ p by lia, ↓reduceIte]
  | case2 pl po hpl b hb h1 x hpr h2 y hle ih =>
    obtain ⟨ih1, ih2⟩ := ih (by lia)
    have hsz : size b = (toArray b).size := size_eq b
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [ih1 p (by lia), toArray_set_getElem?]
      simp only [show po ≠ p by lia, ↓reduceIte]
    · have hc : po < (toArray (mergeGo le sz el er hel her pl (po + (el - pl) + 1) (po + 1)
          (by lia) hpl (by lia) (set b po y (by lia)) (by rw [size_set, hb])).1).size := by
        rw [← size_eq, (mergeGo _ _ _ _ _ _ _ _ _ _ _ _ _ _).2]; lia
      have hx : (toArray b)[pl]'(by lia) = x := (get_eq b pl _).symm
      have hy : (toArray b)[po + (el - pl)]'(by lia) = y := (get_eq b _ _).symm
      rw [seg_eq_cons hc (show er - po = (er - (po + 1)) + 1 by lia), ih2,
        seg_eq_cons (xs := toArray b) (lo := pl) (by lia)
          (show el - pl = (el - (pl + 1)) + 1 by lia),
        seg_eq_cons (xs := toArray b) (lo := po + (el - pl)) (by lia)
          (show er - (po + (el - pl)) = (er - (po + (el - pl) + 1)) + 1 by lia),
        hx, hy, List.cons_merge_cons_neg _ _ _ (by simpa using hle), ← hx,
        ← seg_eq_cons (xs := toArray b) (lo := pl) (by lia)
          (show el - pl = (el - (pl + 1)) + 1 by lia)]
      congr 1
      · have h1 := ih1 po (by lia)
        rw [toArray_set_getElem?] at h1
        simp only [↓reduceIte] at h1
        rw [Array.getElem?_eq_getElem hc] at h1
        exact Option.some.inj h1
      · congr 1
        all_goals
          apply seg_congr
          intro p _ _
          rw [toArray_set_getElem?]
          simp only [show po ≠ p by lia, ↓reduceIte]
  | case3 pl po hpl b hb h1 hpr h2 =>
    have := copyLoop_spec pl po el hel (by lia) b hb (Or.inr (by lia))
    refine ⟨fun p hp => this.1 p (by lia), ?_⟩
    rw [show er - po = el - pl by lia, this.2, show er - (po + (el - pl)) = 0 by lia, seg_zero,
      List.merge_right]
  | case4 pl po hpl b hb h1 hpr =>
    refine ⟨fun _ _ => rfl, ?_⟩
    rw [show el - pl = 0 by lia, seg_zero, List.nil_merge, show po + 0 = po by lia]

theorem set2_spec (b : Buf α) (lo : Nat) (x y : α) (h1 : lo < size b)
    (h2 : lo + 1 < size (set b lo x h1)) :
    (∀ p, (p < lo ∨ lo + 2 ≤ p) →
      (toArray (set (set b lo x h1) (lo + 1) y h2))[p]? = (toArray b)[p]?) ∧
    seg (toArray (set (set b lo x h1) (lo + 1) y h2)) lo 2 = [x, y] := by
  have hs := size_eq b
  simp only [size_set] at h2
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [toArray_set_getElem?, toArray_set_getElem?]
    simp only [show lo + 1 ≠ p by lia, show lo ≠ p by lia, ↓reduceIte]
  · rw [seg_eq_cons (by simp; lia) rfl, seg_eq_cons (by simp; lia) rfl, seg_zero]
    simp [Array.getElem_set]

theorem set3_spec (b : Buf α) (lo : Nat) (x y z : α) (h1 : lo < size b)
    (h2 : lo + 1 < size (set b lo x h1)) (h3 : lo + 2 < size (set (set b lo x h1) (lo + 1) y h2)) :
    (∀ p, (p < lo ∨ lo + 3 ≤ p) →
      (toArray (set (set (set b lo x h1) (lo + 1) y h2) (lo + 2) z h3))[p]? = (toArray b)[p]?) ∧
    seg (toArray (set (set (set b lo x h1) (lo + 1) y h2) (lo + 2) z h3)) lo 3 = [x, y, z] := by
  have hs := size_eq b
  simp only [size_set] at h2 h3
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [toArray_set_getElem?, toArray_set_getElem?, toArray_set_getElem?]
    simp only [show lo + 2 ≠ p by lia, show lo + 1 ≠ p by lia, show lo ≠ p by lia, ↓reduceIte]
  · rw [seg_eq_cons (by simp; lia) rfl, seg_eq_cons (by simp; lia) rfl,
      seg_eq_cons (by simp; lia) rfl, seg_zero]
    simp [Array.getElem_set]

theorem sortSmall_spec (le : α → α → Bool) (sz lo n : Nat) (hlo : lo + n ≤ sz) (b : Buf α)
    (hb : size b = sz) (hn : n ≤ 3) :
    (∀ p, (p < lo ∨ lo + n ≤ p) →
      (toArray (sortSmall le sz lo n hlo b hb).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (sortSmall le sz lo n hlo b hb).1) lo n = (seg (toArray b) lo n).mergeSort le := by
  have hsz : size b = (toArray b).size := size_eq b
  unfold sortSmall
  split
  · rename_i h3
    subst h3
    have e : seg (toArray b) lo 3 =
        [(toArray b)[lo]'(by lia), (toArray b)[lo + 1]'(by lia), (toArray b)[lo + 2]'(by lia)] := by
      rw [seg_eq_cons (by lia) rfl, seg_eq_cons (by lia) rfl, seg_eq_cons (by lia) rfl, seg_zero]
    simp only [e, mergeSort_three, get_eq']
    cases h1 : le (toArray b)[lo] (toArray b)[lo + 1] <;>
      cases h2 : le (toArray b)[lo] (toArray b)[lo + 2] <;>
      cases h3 : le (toArray b)[lo + 1] (toArray b)[lo + 2] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact ⟨fun _ _ => trivial, e⟩ | exact ⟨fun _ _ => rfl, e⟩ |
        exact set3_spec b lo _ _ _ _ _ _
  · split
    · rename_i h3 h2
      subst h2
      have e : seg (toArray b) lo 2 = [(toArray b)[lo]'(by lia), (toArray b)[lo + 1]'(by lia)] := by
        rw [seg_eq_cons (by lia) rfl, seg_eq_cons (by lia) rfl, seg_zero]
      simp only [e, List.mergeSort_pair, get_eq']
      cases h1 : le (toArray b)[lo] (toArray b)[lo + 1] <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | exact ⟨fun _ _ => trivial, e⟩ | exact ⟨fun _ _ => rfl, e⟩ |
          exact set2_spec b lo _ _ _ _
    · rename_i h3 h2
      refine ⟨fun _ _ => rfl, ?_⟩
      obtain _ | _ | n := n
      · simp
      · rw [seg_eq_cons (by lia) rfl, seg_zero, List.mergeSort_singleton]
      · lia

theorem scanLe_spec (le : α → α → Bool) (b : Buf α) (y : α) (e : Nat) (he : e ≤ size b) (i : Nat) :
    ∀ k, i ≤ k → k < scanLe le b y e he i → ∀ x, (toArray b)[k]? = some x → le x y = true := by
  fun_induction scanLe le b y e he i with
  | case1 i h hle ih =>
    intro k hik hk x hx
    rcases Nat.lt_or_eq_of_le hik with hik | hik
    · exact ih k (by lia) hk x hx
    · subst hik
      rw [Array.getElem?_eq_getElem (by rw [← size_eq]; lia), Option.some.injEq] at hx
      rw [← hx, ← get_eq b i (by lia)]; exact hle
  | case2 i h hle => intro k hik hk; lia
  | case3 i h => intro k hik hk; lia

theorem mergeFrom_spec (le : α → α → Bool) (s sz lo n p : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (hp1 : lo ≤ p) (hp2 : p ≤ lo + (n + 1) / 2) (c : Buf α)
    (hc : size c = sz)
    (hpre : ∀ k, lo ≤ k → k < p → ∀ x y, (toArray c)[k]? = some x →
      (toArray c)[lo + (n + 1) / 2]? = some y → le x y = true) :
    (∀ q, (q < lo ∨ lo + n ≤ q) → (q < s ∨ s + (n + 1) / 2 ≤ q) →
      (toArray (mergeFrom le s sz lo n p h4 hn hsn hp1 hp2 c hc).1)[q]? = (toArray c)[q]?) ∧
    seg (toArray (mergeFrom le s sz lo n p h4 hn hsn hp1 hp2 c hc).1) lo n =
      List.merge (seg (toArray c) lo ((n + 1) / 2))
        (seg (toArray c) (lo + (n + 1) / 2) (n - (n + 1) / 2)) le := by
  have hm := sortSeg_halves h4
  have hsz : lo + n ≤ (toArray c).size := by rw [← size_eq]; lia
  unfold mergeFrom
  have i3 := copyLoop_spec p s (lo + (n + 1) / 2) (by lia) (by lia) c hc (Or.inl (by lia))
  have i4 := mergeGo_spec le sz (s + (lo + (n + 1) / 2 - p)) (lo + n) (by lia) (by lia) s
    (lo + (n + 1) / 2) p (by lia) (by lia) (by lia)
    (copyLoop p s (lo + (n + 1) / 2) (by lia) (by lia) c hc).1
    (copyLoop p s (lo + (n + 1) / 2) (by lia) (by lia) c hc).2 (by lia)
  exact merge_skip hm.2.2.1 hn hsz hp1 hp2 hpre i3.1 i3.2 i4.1 i4.2

theorem mergeHalves_spec (le : α → α → Bool) (s sz lo n : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (c : Buf α) (hc : size c = sz) :
    (∀ q, (q < lo ∨ lo + n ≤ q) → (q < s ∨ s + (n + 1) / 2 ≤ q) →
      (toArray (mergeHalves le s sz lo n h4 hn hsn c hc).1)[q]? = (toArray c)[q]?) ∧
    seg (toArray (mergeHalves le s sz lo n h4 hn hsn c hc).1) lo n =
      List.merge (seg (toArray c) lo ((n + 1) / 2))
        (seg (toArray c) (lo + (n + 1) / 2) (n - (n + 1) / 2)) le := by
  have hm := sortSeg_halves h4
  unfold mergeHalves
  refine mergeFrom_spec le s sz lo n _ h4 hn hsn _ _ c hc ?_
  intro k hk1 hk2 x y hx hy
  rw [Array.getElem?_eq_getElem (by rw [← size_eq]; lia), Option.some.injEq] at hy
  rw [← hy, ← get_eq c _ (by lia)]
  exact scanLe_spec le c _ _ _ lo k hk1 hk2 x hx

theorem sortSeg_step (le : α → α → Bool) (s sz lo n : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (c1 c2 : {c : Buf α // size c = sz}) (k1 k2 : Nat)
    (hk1 : k1 ≤ (n + 1) / 2) (hk2 : k2 ≤ (n + 1) / 2)
    (h1f : ∀ p, (p < lo ∨ lo + (n + 1) / 2 ≤ p) → (p < s ∨ s + k1 ≤ p) →
      (toArray c1.1)[p]? = (toArray b)[p]?)
    (h1s : seg (toArray c1.1) lo ((n + 1) / 2) = (seg (toArray b) lo ((n + 1) / 2)).mergeSort le)
    (h2f : ∀ p, (p < lo + (n + 1) / 2 ∨ lo + (n + 1) / 2 + (n - (n + 1) / 2) ≤ p) →
      (p < s ∨ s + k2 ≤ p) → (toArray c2.1)[p]? = (toArray c1.1)[p]?)
    (h2s : seg (toArray c2.1) (lo + (n + 1) / 2) (n - (n + 1) / 2) =
      (seg (toArray c1.1) (lo + (n + 1) / 2) (n - (n + 1) / 2)).mergeSort le)
    (hsz : lo + n ≤ (toArray b).size) :
    (∀ p, (p < lo ∨ lo + n ≤ p) → (p < s ∨ s + (n + 1) / 2 ≤ p) →
      (toArray (mergeHalves le s sz lo n h4 hn hsn c2.1 c2.2).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (mergeHalves le s sz lo n h4 hn hsn c2.1 c2.2).1) lo n =
      (seg (toArray b) lo n).mergeSort le := by
  have h := mergeHalves_spec le s sz lo n h4 hn hsn c2.1 c2.2
  exact sortSeg_combine rfl h4 hn hsz hk1 hk2 h1f h1s h2f h2s h.1 h.2

theorem sortSeg_spec (le : α → α → Bool) (s sz lo n : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) :
    (∀ p, (p < lo ∨ lo + n ≤ p) → (p < s ∨ s + (n + 1) / 2 ≤ p) →
      (toArray (sortSeg le s sz lo n h4 hn hsn b hb).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (sortSeg le s sz lo n h4 hn hsn b hb).1) lo n =
      (seg (toArray b) lo n).mergeSort le := by
  induction n using Nat.strongRecOn generalizing lo b with
  | _ n ih =>
  rw [sortSeg]
  dsimp only
  have hsz : lo + n ≤ (toArray b).size := by rw [← size_eq]; lia
  have hm2 : 2 ≤ (n + 1) / 2 := by lia
  have hm3 : (n + 1) / 2 < n := by lia
  have hm4 : n - (n + 1) / 2 ≤ (n + 1) / 2 := by lia
  have hm5 : 2 ≤ n - (n + 1) / 2 := by lia
  split <;> split
  · rename_i h2 h1
    have i1 := ih ((n + 1) / 2) hm3 lo h1 (by lia) (by lia) b hb
    have i2 := ih (n - (n + 1) / 2) (by lia) (lo + (n + 1) / 2) h2 (by lia) (by lia)
      (sortSeg le s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).1
      (sortSeg le s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).2
    exact sortSeg_step le s sz lo n h4 hn hsn b _ _ _ _ (by lia) (by lia) i1.1 i1.2 i2.1 i2.2 hsz
  · rename_i h2 h1
    have i1 := sortSmall_spec le sz lo ((n + 1) / 2) (by lia) b hb (by lia)
    have i2 := ih (n - (n + 1) / 2) (by lia) (lo + (n + 1) / 2) h2 (by lia) (by lia)
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).1
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).2
    exact sortSeg_step le s sz lo n h4 hn hsn b _ _ 0 _ (by lia) (by lia)
      (fun p hp _ => i1.1 p hp) i1.2 i2.1 i2.2 hsz
  · rename_i h2 h1
    have i1 := ih ((n + 1) / 2) hm3 lo h1 (by lia) (by lia) b hb
    have i2 := sortSmall_spec le sz (lo + (n + 1) / 2) (n - (n + 1) / 2) (by lia)
      (sortSeg le s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).1
      (sortSeg le s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).2 (by lia)
    exact sortSeg_step le s sz lo n h4 hn hsn b _ _ _ 0 (by lia) (by lia) i1.1 i1.2
      (fun p hp _ => i2.1 p hp) i2.2 hsz
  · rename_i h2 h1
    have i1 := sortSmall_spec le sz lo ((n + 1) / 2) (by lia) b hb (by lia)
    have i2 := sortSmall_spec le sz (lo + (n + 1) / 2) (n - (n + 1) / 2) (by lia)
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).1
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).2 (by lia)
    exact sortSeg_step le s sz lo n h4 hn hsn b _ _ 0 0 (by lia) (by lia)
      (fun p hp _ => i1.1 p hp) i1.2 (fun p hp _ => i2.1 p hp) i2.2 hsz


theorem sortSeg'_spec (le : α → α → Bool) (s sz lo n : Nat) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) :
    (∀ p, (p < lo ∨ lo + n ≤ p) → (p < s ∨ s + (n + 1) / 2 ≤ p) →
      (toArray (sortSeg' le s sz lo n hn hsn b hb).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (sortSeg' le s sz lo n hn hsn b hb).1) lo n =
      (seg (toArray b) lo n).mergeSort le := by
  unfold sortSeg'
  split
  · exact sortSeg_spec ..
  · have := sortSmall_spec le sz lo n (by lia) b hb (by lia)
    exact ⟨fun p hp _ => this.1 p hp, this.2⟩

/-- `sortSegs` sorts segment `q` of length `L`, at position `q * L`, for the comparison
`le (q * L)`, for every `q < cnt`. -/
theorem sortSegs_spec (le : Nat → α → α → Bool) (s sz cnt L : Nat) (hs : cnt * L ≤ s)
    (hsz : s + (L + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) (q : Nat) (hq : q < cnt) :
    seg (toArray (sortSegs le s sz cnt L hs hsz b hb).1) (q * L) L =
      (seg (toArray b) (q * L) L).mergeSort (le (q * L)) := by
  unfold sortSegs
  rw [ufold_eq_fold]
  refine (fold_induction (n := cnt) _ (⟨b, hb⟩ : {c : Buf α // size c = sz})
    (fun k (c : {c : Buf α // size c = sz}) =>
      (∀ q, q < k →
        seg (toArray c.1) (q * L) L = (seg (toArray b) (q * L) L).mergeSort (le (q * L))) ∧
      (∀ p, k * L ≤ p → p < s → (toArray c.1)[p]? = (toArray b)[p]?))
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ ?_).1 q hq
  intro k hk c ⟨ih1, ih2⟩
  have hkL : k * L + L ≤ s := by
    have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this; lia
  have h := sortSeg'_spec (le (k * L)) s sz (k * L) L hkL hsz c.1 c.2
  refine ⟨fun q hq => ?_, fun p hp hps => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · have hqL : q * L + L ≤ k * L := by
        have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hq); rw [Nat.succ_mul] at this; lia
      rw [← ih1 q hq]
      apply seg_congr; intro p _ _; exact h.1 p (by lia) (by lia)
    · rw [h.2]
      congr 1
      apply seg_congr; intro p _ _; exact ih2 p (by lia) (by lia)
  · rw [Nat.succ_mul] at hp
    rw [h.1 p (by lia) (by lia), ih2 p (by lia) hps]

theorem toArray_pushN (b : Buf α) (x : α) (k : Nat) :
    toArray (pushN b x k) = toArray b ++ Array.replicate k x := by
  rw [pushN, ufold_eq_fold]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.fold_succ, toArray_push, ih, Array.replicate_succ, Array.append_push]

theorem getElem?_pushN_of_lt (b : Buf α) (x : α) (k p : Nat) (hp : p < size b) :
    (toArray (pushN b x k))[p]? = (toArray b)[p]? := by
  rw [toArray_pushN, Array.getElem?_append_left (by rw [← size_eq]; exact hp)]

theorem getElem?_gatherLanes (outer L inner : Nat) (b : Buf α) (hb : size b = outer * L * inner)
    {p k : Nat} (hp : p < outer * inner) (hk : k < L) :
    (toArray (gatherLanes outer L inner b hb))[p * L + k]? =
      (toArray b)[lanePos L inner (p / inner) (p % inner) k]? := by
  have hpk : p * L + k < outer * inner * L := by
    have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hp); rw [Nat.succ_mul] at this; lia
  have hL : 0 < L := by lia
  have h1 : (p * L + k) / L = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (p * L + k) % L = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  rw [gatherLanes, toArray_ofFn2, Array.getElem?_ofFn]
  simp only [hpk, ↓reduceDIte, get_eq']
  rw [Array.getElem?_eq_getElem (by rw [← size_eq, hb]; exact (lanePos_div_mod hp hk).2)]
  congr 1
  apply getElem_congr_idx
  rw [h1, h2, (lanePos_div_mod hp hk).1]

theorem getElem?_scatterLanes (outer L inner : Nat) (w : Buf α) (hw : outer * inner * L ≤ size w)
    {q r k : Nat} (hq : q < outer) (hr : r < inner) (hk : k < L) :
    (toArray (scatterLanes outer L inner w hw))[lanePos L inner q r k]? =
      (toArray w)[(q * inner + r) * L + k]? := by
  have hpos := lanePos_lt hq hr hk
  have hL : 0 < L := by lia
  have hI : 0 < inner := by lia
  have h1 : lanePos L inner q r k / inner = q * L + k := by
    unfold lanePos
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hI, Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : lanePos L inner q r k % inner = r := by
    unfold lanePos
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have h3 : (q * L + k) / L = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hk, Nat.zero_add]
  have h4 : (q * L + k) % L = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hw' : (q * inner + r) * L + k < (toArray w).size := by
    have := lanePos_lt (outer := outer) (L := inner) (inner := L) hq hk hr
    unfold lanePos at this
    rw [← size_eq]; lia
  rw [scatterLanes, toArray_ofFn2, Array.getElem?_ofFn]
  simp only [show lanePos L inner q r k < outer * L * inner from hpos, ↓reduceDIte, get_eq']
  rw [Array.getElem?_eq_getElem hw']
  congr 1
  apply getElem_congr_idx
  rw [h1, h2, h3, h4, Nat.add_mul, Nat.mul_assoc]
  lia

theorem laneA_scatterLanes (outer L inner : Nat) (w : Buf α) (hw : outer * inner * L ≤ size w)
    {q r : Nat} (hq : q < outer) (hr : r < inner) :
    laneA (toArray (scatterLanes outer L inner w hw)) L inner q r =
      seg (toArray w) ((q * inner + r) * L) L :=
  laneA_eq_seg (w := toArray w) (by rw [← size_eq]; have := (lane_bound (L := L) hq hr).1; lia)
    (fun _ hk => getElem?_scatterLanes outer L inner w hw hq hr hk)

theorem laneA_prefixBuf (w : Buf α) (N : Nat) (h : N ≤ size w) {outer L q r : Nat}
    (hN : outer * L ≤ N) (hq : q < outer) (hr : r < 1) :
    laneA (toArray (prefixBuf w N h)) L 1 q r = seg (toArray w) ((q * 1 + r) * L) L := by
  have hr0 : r = 0 := by lia
  subst hr0
  have hb := lane_bound (L := L) hq hr
  simp only [Nat.mul_one, Nat.add_zero] at hb
  refine laneA_eq_seg (w := toArray w) (L := L) (inner := 1) (q := q) (r := 0)
    (by rw [← size_eq]; simp only [Nat.mul_one, Nat.add_zero]; lia) (fun k hk => ?_)
  have hlt : q * L + k < N := by lia
  rw [lanePos_one, prefixBuf, toArray_ofFn, Array.getElem?_ofFn]
  simp only [Nat.mul_one, Nat.add_zero, hlt, ↓reduceDIte, get_eq']
  exact (Array.getElem?_eq_getElem (by rw [← size_eq]; lia)).symm

theorem seg_pushN_gatherLanes (outer L inner : Nat) (b : Buf α) (hb : size b = outer * L * inner)
    (x : α) (W : Nat) {p : Nat} (hp : p < outer * inner) :
    seg (toArray (pushN (gatherLanes outer L inner b hb) x W)) (p * L) L =
      laneA (toArray b) L inner (p / inner) (p % inner) := by
  have hpl := (lane_bound (L := L) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp))
    (Nat.mod_lt p (by lia : 0 < inner))).1
  rw [Nat.mul_comm (p / inner), Nat.div_add_mod] at hpl
  have hg : size (gatherLanes outer L inner b hb) = outer * inner * L := by
    rw [gatherLanes, size_ofFn2']
  rw [← List.map_id (laneA _ _ _ _ _)]
  refine seg_eq_laneA id (by rw [← size_eq, size_pushN, hg]; lia) (fun k hk => ?_)
  rw [getElem?_pushN_of_lt _ _ _ _ (by rw [hg]; lia), Option.map_id,
    getElem?_gatherLanes _ _ _ _ _ hp hk]
  rfl

theorem seg_pushN_one {outer L : Nat} (b : Buf α) (hb : size b = outer * L * 1) (x : α) (W : Nat)
    {p : Nat} (hp : p < outer * 1) :
    seg (toArray (pushN b x W)) (p * L) L = laneA (toArray b) L 1 (p / 1) (p % 1) := by
  have hpl := (lane_bound (L := L) (inner := 1) hp (Nat.zero_lt_one)).1
  simp only [Nat.mul_one, Nat.add_zero] at hpl hb hp
  rw [← List.map_id (laneA _ _ _ _ _)]
  refine seg_eq_laneA id (by rw [← size_eq, size_pushN]; lia) (fun k hk => ?_)
  rw [getElem?_pushN_of_lt _ _ _ _ (by lia), Option.map_id, Nat.div_one, Nat.mod_one, lanePos_one]
  rfl

/-- `sortLanes` sorts every lane with `List.mergeSort`. -/
theorem laneA_sortLanes (le : α → α → Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) {q r : Nat} (hq : q < outer) (hr : r < inner) :
    laneA (toArray (sortLanes le outer L inner b hb)) L inner q r =
      (laneA (toArray b) L inner q r).mergeSort le := by
  have hp := (lane_bound (L := L) hq hr).2
  unfold sortLanes
  split
  · rename_i h0
    have hL : L = 0 := by
      rw [h0] at hb
      rcases Nat.mul_eq_zero.1 hb.symm with h | h
      · rcases Nat.mul_eq_zero.1 h with h | h
        · lia
        · exact h
      · lia
    subst hL; simp [laneA]
  · rename_i h0
    dsimp only
    split
    · rename_i hi
      subst hi
      rw [laneA_prefixBuf _ _ _ (by rw [hb, Nat.mul_one]; exact Nat.le_refl _) hq hr,
        sortSegs_spec _ _ _ _ _ _ _ _ _ _ hp, seg_pushN_one _ hb _ _ hp, (div_mod_lane hr).1,
        (div_mod_lane hr).2]
    · rw [laneA_scatterLanes _ _ _ _ _ hq hr, sortSegs_spec _ _ _ _ _ _ _ _ _ _ hp,
        seg_pushN_gatherLanes _ _ _ _ _ _ _ hp, (div_mod_lane hr).1, (div_mod_lane hr).2]

theorem getD_eq (b : Buf α) (i : Nat) (d : α) : getD b i d = ((toArray b)[i]?).getD d := by
  unfold getD
  split
  · rename_i h; rw [Array.getElem?_eq_getElem (by rw [← size_eq]; exact h)]; simp
  · rename_i h; rw [Array.getElem?_eq_none (by rw [← size_eq]; lia)]; rfl

theorem seg_pushN_of_le (b : Buf α) (x : α) (W lo n : Nat) (h : lo + n ≤ size b) :
    seg (toArray (pushN b x W)) lo n = seg (toArray b) lo n :=
  seg_congr fun p _ _ => getElem?_pushN_of_lt b x W p (by lia)

theorem seg_gatherLanes (outer L inner : Nat) (b : Buf α) (hb : size b = outer * L * inner)
    {p : Nat} (hp : p < outer * inner) :
    seg (toArray (gatherLanes outer L inner b hb)) (p * L) L =
      laneA (toArray b) L inner (p / inner) (p % inner) := by
  have hpl := (lane_bound (L := L) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp))
    (Nat.mod_lt p (by lia : 0 < inner))).1
  rw [Nat.mul_comm (p / inner), Nat.div_add_mod] at hpl
  have hg : size (gatherLanes outer L inner b hb) = outer * inner * L := by
    rw [gatherLanes, size_ofFn2']
  rw [← List.map_id (laneA _ _ _ _ _)]
  refine seg_eq_laneA id (by rw [← size_eq, hg]; lia) (fun k hk => ?_)
  rw [getElem?_gatherLanes _ _ _ _ _ hp hk, Option.map_id]
  rfl

theorem seg_one {outer L : Nat} (b : Buf α) (hb : size b = outer * L * 1) {p : Nat}
    (hp : p < outer * 1) : seg (toArray b) (p * L) L = laneA (toArray b) L 1 (p / 1) (p % 1) := by
  have hpl := (lane_bound (L := L) (inner := 1) hp (Nat.zero_lt_one)).1
  simp only [Nat.mul_one, Nat.add_zero] at hpl hb hp
  rw [← List.map_id (laneA _ _ _ _ _)]
  refine seg_eq_laneA id (by rw [← size_eq]; lia) (fun k hk => ?_)
  rw [Nat.div_one, Nat.mod_one, lanePos_one, Option.map_id]
  rfl

theorem seg_pushN_ofFn2_range (cnt L W : Nat) {p : Nat} (hp : p < cnt) :
    seg (toArray (pushN (ofFn2 cnt L (fun _ _ => ()) (fun _ k _ => k)) 0 W)) (p * L) L =
      List.range L := by
  have hpl : p * L + L ≤ cnt * L := by
    have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hp); rw [Nat.succ_mul] at this; lia
  rw [seg_pushN_of_le _ _ _ _ _ (by rw [size_ofFn2']; lia),
    seg_eq_filterMap (by rw [← size_eq, size_ofFn2']; lia)]
  rw [filterMap_congr' (g := some) (fun k hk => ?_), List.filterMap_some]
  have hk := List.mem_range.1 hk
  have hlt : p * L + k < cnt * L := by lia
  rw [toArray_ofFn2, Array.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Sorting the positions `0, …, L - 1` of a segment `l` of a buffer by comparing the entries at
these positions is `argsortList`. -/
theorem mergeSort_range_eq_argsortList (le : α → α → Bool) (v : Buf α) (x0 : α) {o L : Nat}
    (hv : o + L ≤ size v) :
    (List.range L).mergeSort (fun i j => le (getD v (o + i) x0) (getD v (o + j) x0)) =
      argsortList le (seg (toArray v) o L) := by
  have hl : (seg (toArray v) o L).length = L := length_seg (by rw [← size_eq]; exact hv)
  unfold argsortList
  rw [List.map_mergeSort (s := fun i j => le (getD v (o + i) x0) (getD v (o + j) x0)),
    List.zipIdx_map_snd, hl,
    List.range_eq_range']
  intro a ha c hc
  obtain ⟨ha1, ha2⟩ := getElem_snd_of_mem_zipIdx ha
  obtain ⟨hc1, hc2⟩ := getElem_snd_of_mem_zipIdx hc
  have e : ∀ i (hi : i < (seg (toArray v) o L).length),
      getD v (o + i) x0 = (seg (toArray v) o L)[i] := by
    intro i hi
    rw [getD_eq, ← Option.getD_some (a := (seg (toArray v) o L)[i]) (b := x0),
      ← List.getElem?_eq_getElem hi,
      getElem?_seg]
    rw [hl] at hi
    simp [hi]
  rw [e _ ha1, e _ hc1, ha2, hc2]

/-- `argsortLanes` gives `argsortList` of every lane. -/
theorem laneA_argsortLanes (le : α → α → Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) {q r : Nat} (hq : q < outer) (hr : r < inner) :
    laneA (toArray (argsortLanes le outer L inner b hb)) L inner q r =
      argsortList le (laneA (toArray b) L inner q r) := by
  have hp := lane_bound (L := L) hq hr
  unfold argsortLanes
  split
  · rename_i h0
    have hL : L = 0 := by
      rw [h0] at hb
      rcases Nat.mul_eq_zero.1 hb.symm with h | h
      · rcases Nat.mul_eq_zero.1 h with h | h
        · lia
        · exact h
      · lia
    subst hL; simp [laneA, argsortList]
  · rename_i h0
    dsimp only
    split
    · rename_i hi
      subst hi
      rw [laneA_prefixBuf _ _ _ (by rw [hb, Nat.mul_one]; exact Nat.le_refl _) hq hr,
        sortSegs_spec _ _ _ _ _ _ _ _ _ _ hp.2, seg_pushN_ofFn2_range _ _ _ hp.2]
      rw [mergeSort_range_eq_argsortList le b _ (by rw [hb]; lia), seg_one b hb hp.2,
        (div_mod_lane hr).1, (div_mod_lane hr).2]
    · rename_i hi
      rw [laneA_scatterLanes _ _ _ _ _ hq hr, sortSegs_spec _ _ _ _ _ _ _ _ _ _ hp.2,
        seg_pushN_ofFn2_range _ _ _ hp.2]
      rw [mergeSort_range_eq_argsortList le _ _ (by rw [gatherLanes, size_ofFn2']; lia),
        seg_gatherLanes _ _ _ _ _ hp.2, (div_mod_lane hr).1, (div_mod_lane hr).2]

end Storage

theorem insertIdx_getD {i : List Nat} {axis : Nat} (x : Nat) (h : axis ≤ i.length) :
    (i.insertIdx axis x).getD axis 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [List.length_insertIdx, h]; lia)]
  simp

theorem insertIdx_eq_take_drop {β : Type u} {l : List β} {i : Nat} (x : β) (h : i ≤ l.length) :
    l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction l generalizing i with
  | nil => cases i <;> simp_all
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.insertIdx_succ_cons, ih (by simpa using h)]

theorem inBounds_take_drop_eraseIdx {s : Shape} {axis : Nat} (hax : axis < s.length) {i : List Nat}
    (hi : InBounds i (s.eraseIdx axis)) :
    InBounds (i.take axis) (s.take axis) ∧ InBounds (i.drop axis) (s.drop (axis + 1)) := by
  have hl : i.length = s.length - 1 := by rw [hi.length_eq, List.length_eraseIdx_of_lt hax]
  rw [List.eraseIdx_eq_take_drop_succ, ← List.take_append_drop axis i] at hi
  have hlen : (i.take axis).length = (s.take axis).length := by simp; lia
  exact ⟨hi.append_left hlen, by simpa using hi.append_right hlen⟩

/-- The row-major position of the entry of a lane: see `Storage.lanePos`. -/
theorem flatIndex_insertIdx {s : Shape} {axis : Nat} (hax : axis < s.length) {i : List Nat}
    (hi : InBounds i (s.eraseIdx axis)) (k : Nat) :
    flatIndex s (i.insertIdx axis k) = Storage.lanePos (s.getD axis 0) (size (s.drop (axis + 1)))
      (flatIndex (s.take axis) (i.take axis)) (flatIndex (s.drop (axis + 1)) (i.drop axis)) k := by
  have hl : i.length = s.length - 1 := by rw [hi.length_eq, List.length_eraseIdx_of_lt hax]
  have hlen : (i.take axis).length = (s.take axis).length := by simp; lia
  conv => lhs; rw [← List.take_append_drop axis s, List.drop_eq_getElem_cons hax]
  rw [insertIdx_eq_take_drop _ (by lia), flatIndex_append hlen, flatIndex_cons_cons, size_cons,
    Storage.lanePos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some,
    Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem eraseIdx_insertIdx_getD {s : Shape} {axis : Nat} (hax : axis < s.length) {j : List Nat}
    (hj : InBounds j s) : (j.eraseIdx axis).insertIdx axis (j.getD axis 0) = j := by
  have hlen : axis < j.length := by rw [hj.length_eq]; exact hax
  rw [eraseIdx_insertIdx_eq_set hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    Option.getD_some, List.set_getElem_self]

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

theorem getElem_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) (k : Nat) (hk : k < (a.lane axis i).length) :
    (a.lane axis i)[k] =
      a[i.insertIdx axis k]'(select_inBounds (by rwa [length_lane a axis hi] at hk) hi) := by
  simp [lane_eq_ofFn a axis hi]

/-- A lane of `a`, as a lane of its buffer (see `Storage.sortLanes`). -/
theorem lane_eq_laneA (a : NDArray α) {axis : Nat} (hax : axis < a.ndim) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    a.lane axis i = Storage.laneA a.toArray (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) (flatIndex (a.shape.take axis) (i.take axis))
      (flatIndex (a.shape.drop (axis + 1)) (i.drop axis)) := by
  unfold lane Storage.laneA
  apply filterMap_congr'
  intro k hk
  have hin := select_inBounds (List.mem_range.1 hk) hi
  rw [getElem?_pos a _ hin, getElem_eq_toArray, ← flatIndex_insertIdx hax hi k,
    Array.getElem?_eq_getElem]

@[simp] theorem shape_mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length)
    (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : (a.mapLanes f hf axis hax).shape = a.shape := by rfl

/-- The entry of `mapLanes f` at `j` is the entry at position `j[axis]` of `f` of the lane through
`j`. -/
theorem getElem_mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α)
    (axis : Nat) (hax : axis < a.ndim) (j : List Nat) (hj : InBounds j (a.mapLanes f hf axis hax).shape) :
    (a.mapLanes f hf axis hax)[j] =
      (f (a.lane axis (j.eraseIdx axis)))[j.getD axis 0]'(by
        rw [hf]; exact getD_lt_length_lane a hax hj) := by
  have hj' : InBounds j a.shape := hj
  simp only [mapLanes, getElem_ofFn, Array.getElem_ofFn, List.getElem_toArray,
    unflattenIndex_flatIndex (hj'.eraseIdx axis)]

/-- The lanes of `mapLanes f` are the images by `f` of the lanes of `a`. -/
theorem lane_mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α)
    (axis : Nat) (hax : axis < a.ndim) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.mapLanes f hf axis hax).lane axis i = f (a.lane axis i) := by
  have hlen : axis ≤ i.length := by
    rw [hi.length_eq, List.length_eraseIdx_of_lt hax]; simp only [ndim] at hax; lia
  have hl : ((a.mapLanes f hf axis hax).lane axis i).length = (f (a.lane axis i)).length := by
    rw [hf, length_lane (a.mapLanes f hf axis hax) axis hi, length_lane _ axis hi]; rfl
  apply List.ext_getElem hl
  intro k hk _
  rw [getElem_lane (a.mapLanes f hf axis hax) axis hi, getElem_mapLanes]
  simp only [List.eraseIdx_insertIdx_self, insertIdx_getD k hlen]

variable (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)

@[simp] theorem shape_sortBy : (a.sortBy le axis hax).shape = a.shape := by rfl

@[simp] theorem shape_argsortBy : (a.argsortBy le axis hax).shape = a.shape := by rfl

variable {i : List Nat}

/-- Every lane of the sorted array is the sorted lane. -/
theorem lane_sortBy (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.sortBy le axis hax).lane axis i = (a.lane axis i).mergeSort le := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.sortBy le axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_sortLanes le _ _ _ a.buf _ (flatIndex_lt hb.1) (flatIndex_lt hb.2)

/-- Every lane of `argsortBy` is `argsortList` of the lane. -/
theorem lane_argsortBy (hi : InBounds i (a.shape.eraseIdx axis)) :
    (a.argsortBy le axis hax).lane axis i = argsortList le (a.lane axis i) := by
  have hb := inBounds_take_drop_eraseIdx hax hi
  rw [lane_eq_laneA (a.argsortBy le axis hax) hax hi, lane_eq_laneA a hax hi]
  exact Storage.laneA_argsortLanes le _ _ _ a.buf _ (flatIndex_lt hb.1) (flatIndex_lt hb.2)

theorem getElem_sortBy (j : List Nat) (hj : InBounds j (a.sortBy le axis hax).shape) :
    (a.sortBy le axis hax)[j] =
      ((a.lane axis (j.eraseIdx axis)).mergeSort le)[j.getD axis 0]'(by
        rw [List.length_mergeSort]; exact getD_lt_length_lane a hax hj) := by
  have hj' : InBounds j a.shape := hj
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.sortBy le axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_sortBy le a axis hax (hj'.eraseIdx axis)]
  · rw [length_lane (a.sortBy le axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

theorem getElem_argsortBy (j : List Nat) (hj : InBounds j (a.argsortBy le axis hax).shape) :
    (a.argsortBy le axis hax)[j] =
      (argsortList le (a.lane axis (j.eraseIdx axis)))[j.getD axis 0]'(by
        rw [length_argsortList]; exact getD_lt_length_lane a hax hj) := by
  have hj' : InBounds j a.shape := hj
  rw [getElem_congr (eraseIdx_insertIdx_getD hax hj').symm,
    ← getElem_lane (a.argsortBy le axis hax) axis (hj'.eraseIdx axis)]
  · simp only [lane_argsortBy le a axis hax (hj'.eraseIdx axis)]
  · rw [length_lane (a.argsortBy le axis hax) axis (hj'.eraseIdx axis)]
    exact getD_lt_of_inBounds hax hj'

/-- Every lane of the sorted array is a permutation of the lane of `a`. -/
theorem lane_sortBy_perm (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sortBy le axis hax).lane axis i).Perm (a.lane axis i) := by
  rw [lane_sortBy le a axis hax hi]
  exact List.mergeSort_perm _ _

/-- Every lane of the sorted array is sorted, when `le` is transitive and total. -/
theorem pairwise_lane_sortBy (hi : InBounds i (a.shape.eraseIdx axis)) (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) :
    ((a.sortBy le axis hax).lane axis i).Pairwise fun x y => le x y := by
  rw [lane_sortBy le a axis hax hi]
  exact List.pairwise_mergeSort trans total _

/-- Every lane of `argsortBy` is a permutation of the positions along `axis`. -/
theorem lane_argsortBy_perm (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.argsortBy le axis hax).lane axis i).Perm (List.range (a.shape.getD axis 0)) := by
  rw [lane_argsortBy le a axis hax hi, ← length_lane a axis hi]
  exact argsortList_perm le _

/-- `argsortBy` is stable: along every lane, when `p < q` and the entry at `p` comes before the entry
at `q` for `le` (for instance, when they compare as equal), position `p` comes before position `q`. -/
theorem sublist_lane_argsortBy (hi : InBounds i (a.shape.eraseIdx axis)) (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) {p q : Nat} (hpq : p < q) (hq : q < a.shape.getD axis 0)
    (h : le (a[i.insertIdx axis p]'(select_inBounds (by lia) hi))
      (a[i.insertIdx axis q]'(select_inBounds hq hi))) :
    [p, q].Sublist ((a.argsortBy le axis hax).lane axis i) := by
  rw [lane_argsortBy le a axis hax hi]
  refine sublist_argsortList le _ trans total hpq (by rwa [length_lane a axis hi]) ?_
  rwa [getElem_lane a axis hi, getElem_lane a axis hi]

theorem argsortBy_lt (j : List Nat) (hj : InBounds j (a.argsortBy le axis hax).shape) :
    (a.argsortBy le axis hax)[j] < a.shape.getD axis 0 := by
  have hj' : InBounds j a.shape := hj
  rw [getElem_argsortBy, ← length_lane a axis (hj'.eraseIdx axis)]
  exact argsortList_lt le _ _

theorem inBounds_set_argsortBy (j : List Nat) (hj : InBounds j (a.argsortBy le axis hax).shape) :
    InBounds (j.set axis (a.argsortBy le axis hax)[j]) a.shape := by
  have hj' : InBounds j a.shape := hj
  have := hj'.set (k := axis) (argsortBy_lt le a axis hax j hj)
  have hax' : axis < a.shape.length := hax
  have e : a.shape.set axis (a.shape.getD axis 0) = a.shape := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some,
      List.set_getElem_self]
  rwa [e] at this

/-- `sort` is `take_along_axis` of `argsort`: the entry of the sorted array at `j` is the entry of `a`
at `j` with its coordinate along `axis` replaced by the entry of `argsortBy` at `j`. -/
theorem getElem_sortBy_eq (j : List Nat) (hj : InBounds j (a.sortBy le axis hax).shape) :
    (a.sortBy le axis hax)[j] =
      a[j.set axis (a.argsortBy le axis hax)[j]]'(inBounds_set_argsortBy le a axis hax j (by simpa using hj)) := by
  have hj' : InBounds j a.shape := hj
  have hlen : axis < j.length := by rw [hj'.length_eq]; exact hax
  rw [getElem_sortBy, getElem_congr (eraseIdx_insertIdx_eq_set hlen _).symm,
    ← getElem_lane a axis (hj'.eraseIdx axis)]
  · simp only [getElem_argsortBy le a axis hax j hj]
    exact (getElem_getElem_argsortList le _ _).symm
  · rw [length_lane a axis (hj'.eraseIdx axis)]
    exact argsortBy_lt le a axis hax j hj

end NDArray

/-! ### The array API's `sort` and `argsort` -/

namespace NDArray

variable {α : Type u} [Storage α] [SortOrder α]

theorem sort_eq_sortBy (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool) :
    a.sort axis hax descending = a.sortBy (SortOrder.cmp descending) axis hax := by
  cases descending <;> rfl

theorem argsort_eq_argsortBy (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) :
    a.argsort axis hax descending = a.argsortBy (SortOrder.cmp descending) axis hax := by
  cases descending <;> rfl

/-- For a lawful sort order, every lane of `sort` is sorted, ascending or descending. This applies to
the integer types, `Bool`, `Float` and `Float32` (see `pairwise_lane_sort_float`). -/
theorem pairwise_lane_sort [LawfulSortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sort axis hax descending).lane axis i).Pairwise fun x y =>
      SortOrder.cmp descending x y := by
  rw [sort_eq_sortBy]
  exact pairwise_lane_sortBy _ a axis hax hi (LawfulSortOrder.cmp_trans descending)
    (LawfulSortOrder.cmp_total descending)

/-- For a lawful sort order, `argsort` is stable, ascending or descending: when `p < q` and the entry
at `p` may come before the entry at `q` (for instance, when they are equal), `p` comes before `q`.
This applies to the integer types, `Bool`, `Float` and `Float32`; for floats, two NaNs compare both
ways, so their positions keep their order. -/
theorem sublist_lane_argsort [LawfulSortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool) {i : List Nat} (hi : InBounds i (a.shape.eraseIdx axis)) {p q : Nat}
    (hpq : p < q) (hq : q < a.shape.getD axis 0)
    (h : SortOrder.cmp descending (a[i.insertIdx axis p]'(select_inBounds (by lia) hi))
      (a[i.insertIdx axis q]'(select_inBounds hq hi))) :
    [p, q].Sublist ((a.argsort axis hax descending).lane axis i) := by
  rw [argsort_eq_argsortBy]
  exact sublist_lane_argsortBy _ a axis hax hi (LawfulSortOrder.cmp_trans descending)
    (LawfulSortOrder.cmp_total descending) hpq hq h

/-- Every lane of `sort` of an array of `Float`, ascending or descending, is sorted with the NaNs
last: of two entries `x` before `y`, either `y` is NaN, or `x` is a number and `x ≤ y` (`y ≤ x` when
descending). -/
theorem pairwise_lane_sort_float (a : NDArray Float) (axis : Nat)
    (hax : axis < a.ndim) (descending : Bool) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sort axis hax descending).lane axis i).Pairwise fun x y =>
      y.isNaN = true ∨ (x.isNaN = false ∧ if descending then y ≤ x else x ≤ y) := by
  refine (pairwise_lane_sort a axis hax descending hi).imp fun h => ?_
  cases descending
  · exact (SortOrder.ofFloat_le_iff _ _ _).1 h
  · exact (SortOrder.ofFloat_ge_iff _ _ _).1 h

/-- Every lane of `sort` of an array of `Float32`, ascending or descending, is sorted with the NaNs
last: of two entries `x` before `y`, either `y` is NaN, or `x` is a number and `x ≤ y` (`y ≤ x` when
descending). -/
theorem pairwise_lane_sort_float32 (a : NDArray Float32) (axis : Nat)
    (hax : axis < a.ndim) (descending : Bool) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    ((a.sort axis hax descending).lane axis i).Pairwise fun x y =>
      y.isNaN = true ∨ (x.isNaN = false ∧ if descending then y ≤ x else x ≤ y) := by
  refine (pairwise_lane_sort a axis hax descending hi).imp fun h => ?_
  cases descending
  · exact (SortOrder.ofFloat_le_iff _ _ _).1 h
  · exact (SortOrder.ofFloat_ge_iff _ _ _).1 h

theorem sort?_none (a : NDArray α) (descending stable : Bool) :
    a.sort? none descending stable = some (a.flatten.sort 0 (by simp [flatten, ndim]) descending) := by rfl

/-- `sort?` succeeds along a valid axis. -/
theorem sort?_eq {a : NDArray α} {ax : Int} {k : Nat} (hk : normalizeAxis a.ndim ax = some k)
    (descending stable : Bool) :
    a.sort? (some ax) descending stable = some (a.sort k (normalizeAxis_lt hk) descending) := by
  simp only [sort?]
  split
  · rename_i h; rw [hk] at h; cases h
  · rename_i k' h; rw [hk] at h; cases h; rfl

/-- `argsort?` succeeds along a valid axis of an array with axes. -/
theorem argsort?_eq {a : NDArray α} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (descending stable : Bool) :
    a.argsort? (some ax) descending stable = some (a.argsort k (normalizeAxis_lt hk) descending) := by
  simp only [argsort?, hnd, ↓reduceIte]
  split
  · rename_i h; rw [hk] at h; cases h
  · rename_i k' h; rw [hk] at h; cases h; rfl

/-- `sort!` is the result of `sort?` when it succeeds. -/
theorem sort!_eq {a b : NDArray α} {axis : Option Int} {descending : Bool}
    (h : a.sort? axis descending = some b) : a.sort! axis descending = b := by
  simp [sort!, h, getOrPanic]

/-- `argsort!` is the result of `argsort?` when it succeeds. -/
theorem argsort!_eq {a : NDArray α} {b : NDArray Nat} {axis : Option Int} {descending : Bool}
    (h : a.argsort? axis descending = some b) : a.argsort! axis descending = b := by
  simp [argsort!, h, getOrPanic]

end NDArray

end Numeric
