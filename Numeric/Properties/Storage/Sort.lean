/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.Storage.Sort
import all Numeric.Storage.Sort
public import Numeric.Properties.Storage

/-!
# Properties of `Numeric.Storage.Sort`

`Storage.sortSeg` runs `List.mergeSort` on a segment of a buffer (`sortSeg_spec`), so that
`Storage.sortLanes` sorts every lane of a buffer by `List.mergeSort` (`laneA_sortLanes`) and
`Storage.argsortLanes` gives `argsortList` of every lane (`laneA_argsortLanes`).
-/

public section

universe u v

namespace Numeric

/-! ### Sorting lists -/

section Lists

variable {α : Type u} (le : α → α → Bool) (l : List α)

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

/-- The entry of `l` at the `k`-th position given by `argsortList` is the `k`-th entry of the sorted
list. -/
theorem getElem_getElem_argsortList {k : Nat} (hk : k < (argsortList le l).length) :
    l[(argsortList le l)[k]]'(argsortList_lt le l hk) = (l.mergeSort le)[k]'(by simpa using hk) := by
  have hk' : k < (l.zipIdx.mergeSort fun p q => le p.1 q.1).length := by simpa using hk
  obtain ⟨_, h⟩ := List.mem_zipIdx' (List.mem_mergeSort.1 (List.getElem_mem hk'))
  simp only [List.get_eq_getElem] at h
  simp only [argsortList, List.getElem_map]
  rw [← h]
  simp only [← List.map_fst_mergeSort_zipIdx le l, List.getElem_map]

/-- `argsortList` is stable: when `p < q` and `l[p]` comes before `l[q]` for `le` (for instance,
when they compare as equal), position `p` comes before position `q`. -/
theorem sublist_argsortList (trans : ∀ a b c : α, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b || le b a) {p q : Nat} (hpq : p < q) (hq : q < l.length)
    (h : le (l[p]'(by lia)) l[q]) : [p, q].Sublist (argsortList le l) := by
  have hsub := List.pair_getElem_sublist l.zipIdx hpq (by simpa using hq)
  have := List.pair_sublist_mergeSort (le := fun p q : α × Nat => le p.1 q.1)
    (fun a b c hab hbc => trans _ _ _ hab hbc) (fun a b => total _ _) (by simpa using h) hsub
  have := this.map (·.2)
  simpa [argsortList] using this

/-- `argsortList` as the sort of the pairs of the entries and their positions. -/
theorem argsortList_eq_zip_range {L : Nat} (hL : l.length = L) :
    argsortList le l = ((l.zip (List.range L)).mergeSort fun p q => le p.1 q.1).map Prod.snd := by
  rw [argsortList, List.zipIdx_eq_zip_range', hL, List.range_eq_range']

end Lists

/-! ### Sorting buffers -/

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

theorem seg_zip {β : Type v} (xs : Array α) (ys : Array β) (lo n : Nat) :
    seg (xs.zip ys) lo n = (seg xs lo n).zip (seg ys lo n) := by
  simp only [seg, Array.toList_zip, List.zip_eq_zipWith, List.drop_zipWith, List.take_zipWith]

theorem length_seg_eq {β : Type v} {xs : Array α} {ys : Array β} (h : xs.size = ys.size)
    (lo n : Nat) : (seg xs lo n).length = (seg ys lo n).length := by
  simp [seg, h]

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
    List.merge_append_cons_of_forall_le]
  intro x hx
  obtain ⟨k, hkx⟩ := List.mem_iff_getElem?.1 hx
  rw [getElem?_seg] at hkx
  split at hkx
  · exact hpre (lo + k) (by lia) (by lia) x _ hkx (Array.getElem?_eq_getElem hy)
  · simp at hkx

/-- When the first run is sorted for a transitive comparison and its last entry comes before the
first entry of the second run, their merge is their concatenation. -/
theorem merge_seg_of_le {le : α → α → Bool} (htrans : ∀ a b c, le a b = true → le b c = true →
    le a c = true) {xs : Array α} {lo m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (hsz : lo + m + k ≤ xs.size) (hsorted : (seg xs lo m).Pairwise (fun a b => le a b = true))
    (hle : le (xs[lo + m - 1]'(by lia)) (xs[lo + m]'(by lia)) = true) :
    List.merge (seg xs lo m) (seg xs (lo + m) k) le = seg xs lo (m + k) := by
  have e1 : seg xs lo m = seg xs lo (m - 1) ++ [xs[lo + m - 1]'(by lia)] := by
    have := seg_add xs lo (m - 1) 1
    rw [show m - 1 + 1 = m by lia] at this
    rw [this, seg_succ (by lia), seg_zero]
    have e : lo + (m - 1) = lo + m - 1 := by lia
    simp only [e]
  have e2 : seg xs (lo + m) k = xs[lo + m]'(by lia) :: seg xs (lo + m + 1) (k - 1) :=
    seg_eq_cons (by lia) (by lia)
  have hall : ∀ x ∈ seg xs lo m, le x (xs[lo + m]'(by lia)) = true := by
    intro x hx
    rw [e1] at hsorted hx
    rcases List.mem_append.1 hx with hx | hx
    · exact htrans _ _ _ ((List.pairwise_append.1 hsorted).2.2 x hx _ List.mem_cons_self) hle
    · rw [List.mem_singleton.1 hx]; exact hle
  have key := List.merge_append_cons_of_forall_le (Q := []) (ys := seg xs (lo + m + 1) (k - 1)) hall
  rw [List.append_nil, List.nil_merge] at key
  rw [seg_add, e2, key]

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
    rw [h4s, List.mergeSort_eq_merge_take_drop le, hl, hm, seg_take hm1, seg_drop, ← h1s]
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

theorem seg_eq_laneA {β : Type v} {b : Array α} {w : Array β} (F : α → β) {L inner p : Nat}
    (hw : p * L + L ≤ w.size)
    (h : ∀ k, k < L → w[p * L + k]? = (b[lanePos L inner (p / inner) (p % inner) k]?).map F) :
    seg w (p * L) L = (laneA b L inner (p / inner) (p % inner)).map F := by
  rw [seg_eq_filterMap hw, laneA, List.map_filterMap]
  apply List.filterMap_congr_left
  intro k hk
  rw [h k (List.mem_range.1 hk)]

/-- The only lane of a buffer of `n` entries, with `outer = inner = 1`, is the whole buffer. -/
theorem laneA_flat {β : Type v} (xs : Array β) {n : Nat} (h : xs.size = n) :
    laneA xs n 1 0 0 = xs.toList := by
  have e : (List.range n).filterMap (fun k => xs[lanePos n 1 0 0 k]?) =
      (List.range n).filterMap (fun k => xs[0 + k]?) := by
    apply List.filterMap_congr_left; intro k _; rw [lanePos_one]; simp
  rw [laneA, e, ← seg_eq_filterMap (by lia)]
  simp [seg, ← h, List.take_of_length_le]

theorem laneA_eq_seg {β : Type v} {out w : Array β} {L inner q r : Nat}
    (hw : (q * inner + r) * L + L ≤ w.size)
    (h : ∀ k, k < L → out[lanePos L inner q r k]? = w[(q * inner + r) * L + k]?) :
    laneA out L inner q r = seg w ((q * inner + r) * L) L := by
  rw [seg_eq_filterMap hw, laneA]
  apply List.filterMap_congr_left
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
    simp only [e, List.mergeSort_triple, get_eq']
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
  have hsz : lo + n ≤ (toArray c).size := by rw [← size_eq]; lia
  unfold mergeFrom
  have i3 := copyLoop_spec p s (lo + (n + 1) / 2) (by lia) (by lia) c hc (Or.inl (by lia))
  have i4 := mergeGo_spec le sz (s + (lo + (n + 1) / 2 - p)) (lo + n) (by lia) (by lia) s
    (lo + (n + 1) / 2) p (by lia) (by lia) (by lia)
    (copyLoop p s (lo + (n + 1) / 2) (by lia) (by lia) c hc).1
    (copyLoop p s (lo + (n + 1) / 2) (by lia) (by lia) c hc).2 (by lia)
  exact merge_skip (by lia) hn hsz hp1 hp2 hpre i3.1 i3.2 i4.1 i4.2

theorem mergeHalves_spec (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (c : Buf α) (hc : size c = sz)
    (hlaw : lawful = true → (∀ a b c, le a b = true → le b c = true → le a c = true) ∧
      (seg (toArray c) lo ((n + 1) / 2)).Pairwise (fun a b => le a b = true)) :
    (∀ q, (q < lo ∨ lo + n ≤ q) → (q < s ∨ s + (n + 1) / 2 ≤ q) →
      (toArray (mergeHalves le lawful s sz lo n h4 hn hsn c hc).1)[q]? = (toArray c)[q]?) ∧
    seg (toArray (mergeHalves le lawful s sz lo n h4 hn hsn c hc).1) lo n =
      List.merge (seg (toArray c) lo ((n + 1) / 2))
        (seg (toArray c) (lo + (n + 1) / 2) (n - (n + 1) / 2)) le := by
  unfold mergeHalves
  dsimp only
  split
  · rename_i hskip
    simp only [Bool.and_eq_true, get_eq'] at hskip
    obtain ⟨htrans, hsorted⟩ := hlaw hskip.1
    refine ⟨fun _ _ _ => rfl, ?_⟩
    have hsz : lo + n ≤ (toArray c).size := by rw [← size_eq]; lia
    rw [merge_seg_of_le htrans (by lia) (by lia) (by lia) hsorted hskip.2,
      show (n + 1) / 2 + (n - (n + 1) / 2) = n by lia]
  · refine mergeFrom_spec le s sz lo n _ h4 hn hsn _ _ c hc ?_
    intro k hk1 hk2 x y hx hy
    rw [Array.getElem?_eq_getElem (by rw [← size_eq]; lia), Option.some.injEq] at hy
    rw [← hy, ← get_eq c _ (by lia)]
    exact scanLe_spec le c _ _ _ lo k hk1 hk2 x hx

theorem sortSeg_step (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (hlaw : lawful = true → IsTotalPreorder le)
    (b : Buf α) (c1 c2 : {c : Buf α // size c = sz}) (k1 k2 : Nat)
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
      (toArray (mergeHalves le lawful s sz lo n h4 hn hsn c2.1 c2.2).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (mergeHalves le lawful s sz lo n h4 hn hsn c2.1 c2.2).1) lo n =
      (seg (toArray b) lo n).mergeSort le := by
  have h := mergeHalves_spec le lawful s sz lo n h4 hn hsn c2.1 c2.2 fun hl => by
    obtain ⟨htrans, htotal⟩ := hlaw hl
    refine ⟨htrans, ?_⟩
    rw [seg_congr (ys := toArray c1.1) (fun p _ _ => h2f p (by lia) (by lia)), h1s]
    exact List.pairwise_mergeSort htrans htotal _
  exact sortSeg_combine rfl h4 hn hsz hk1 hk2 h1f h1s h2f h2s h.1 h.2

theorem sortSeg_spec (le : α → α → Bool) (lawful : Bool) (hlaw : lawful = true → IsTotalPreorder le)
    (s sz lo n : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) :
    (∀ p, (p < lo ∨ lo + n ≤ p) → (p < s ∨ s + (n + 1) / 2 ≤ p) →
      (toArray (sortSeg le lawful s sz lo n h4 hn hsn b hb).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (sortSeg le lawful s sz lo n h4 hn hsn b hb).1) lo n =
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
      (sortSeg le lawful s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).1
      (sortSeg le lawful s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).2
    exact sortSeg_step le lawful s sz lo n h4 hn hsn hlaw b _ _ _ _ (by lia) (by lia) i1.1 i1.2 i2.1 i2.2 hsz
  · rename_i h2 h1
    have i1 := sortSmall_spec le sz lo ((n + 1) / 2) (by lia) b hb (by lia)
    have i2 := ih (n - (n + 1) / 2) (by lia) (lo + (n + 1) / 2) h2 (by lia) (by lia)
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).1
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).2
    exact sortSeg_step le lawful s sz lo n h4 hn hsn hlaw b _ _ 0 _ (by lia) (by lia)
      (fun p hp _ => i1.1 p hp) i1.2 i2.1 i2.2 hsz
  · rename_i h2 h1
    have i1 := ih ((n + 1) / 2) hm3 lo h1 (by lia) (by lia) b hb
    have i2 := sortSmall_spec le sz (lo + (n + 1) / 2) (n - (n + 1) / 2) (by lia)
      (sortSeg le lawful s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).1
      (sortSeg le lawful s sz lo ((n + 1) / 2) h1 (by lia) (by lia) b hb).2 (by lia)
    exact sortSeg_step le lawful s sz lo n h4 hn hsn hlaw b _ _ _ 0 (by lia) (by lia) i1.1 i1.2
      (fun p hp _ => i2.1 p hp) i2.2 hsz
  · rename_i h2 h1
    have i1 := sortSmall_spec le sz lo ((n + 1) / 2) (by lia) b hb (by lia)
    have i2 := sortSmall_spec le sz (lo + (n + 1) / 2) (n - (n + 1) / 2) (by lia)
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).1
      (sortSmall le sz lo ((n + 1) / 2) (by lia) b hb).2 (by lia)
    exact sortSeg_step le lawful s sz lo n h4 hn hsn hlaw b _ _ 0 0 (by lia) (by lia)
      (fun p hp _ => i1.1 p hp) i1.2 (fun p hp _ => i2.1 p hp) i2.2 hsz

theorem chainLe_pairwise (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (b : Buf α) (e : Nat)
    (he : e ≤ size b) (i : Nat) (h : chainLe le b e he i = true) :
    (seg (toArray b) i (e - i)).Pairwise (fun x y => le x y = true) := by
  fun_induction chainLe le b e he i with
  | case1 i hi ih =>
    simp only [Bool.and_eq_true, get_eq'] at h
    have ih := ih h.2
    rw [seg_eq_cons (by rw [← size_eq]; lia) (show e - i = (e - (i + 1)) + 1 by lia)]
    rw [seg_eq_cons (by rw [← size_eq]; lia) (show e - (i + 1) = (e - (i + 1 + 1)) + 1 by lia)]
      at ih ⊢
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact htrans _ _ _ h.1 (List.rel_of_pairwise_cons ih hy)
  | case2 i hi =>
    rcases Nat.lt_or_ge i e with h' | h'
    · rw [seg_eq_cons (by rw [← size_eq]; lia) (show e - i = 0 + 1 by lia), seg_zero]
      exact List.pairwise_singleton _ _
    · rw [show e - i = 0 by lia, seg_zero]
      exact List.Pairwise.nil

theorem chainGt_pairwise (le : α → α → Bool) (hlaw : IsTotalPreorder le) (b : Buf α) (e : Nat)
    (he : e ≤ size b) (i : Nat) (h : chainGt le b e he i = true) :
    (seg (toArray b) i (e - i)).Pairwise (fun x y => le x y = false) := by
  have htr : ∀ x y z, le x y = false → le y z = false → le x z = false := by
    intro x y z hxy hyz
    cases hxz : le x z
    · rfl
    · have h1 := hlaw.2 y z
      simp only [hyz, Bool.false_or] at h1
      have := hlaw.1 _ _ _ hxz h1
      simp [hxy] at this
  fun_induction chainGt le b e he i with
  | case1 i hi ih =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, get_eq'] at h
    have ih := ih h.2
    rw [seg_eq_cons (by rw [← size_eq]; lia) (show e - i = (e - (i + 1)) + 1 by lia)]
    rw [seg_eq_cons (by rw [← size_eq]; lia) (show e - (i + 1) = (e - (i + 1 + 1)) + 1 by lia)]
      at ih ⊢
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact htr _ _ _ h.1 (List.rel_of_pairwise_cons ih hy)
  | case2 i hi =>
    rcases Nat.lt_or_ge i e with h' | h'
    · rw [seg_eq_cons (by rw [← size_eq]; lia) (show e - i = 0 + 1 by lia), seg_zero]
      exact List.pairwise_singleton _ _
    · rw [show e - i = 0 by lia, seg_zero]
      exact List.Pairwise.nil

theorem reverseLoop_spec {sz : Nat} (i j : Nat) (hj : j < sz) (b : Buf α) (hb : size b = sz)
    (hij : i ≤ j + 1) (p : Nat) :
    (toArray (reverseLoop i j hj b hb).1)[p]? =
      if i ≤ p ∧ p ≤ j then (toArray b)[i + j - p]? else (toArray b)[p]? := by
  fun_induction reverseLoop i j hj b hb with
  | case1 i j hj b hb h x y ih =>
    rw [ih (by lia)]
    have hjb : j < (toArray b).size := by rw [← size_eq]; lia
    have hx : (toArray b)[i]? = some x := by
      rw [Array.getElem?_eq_getElem (by lia)]; simp [x]
    have hy : (toArray b)[j]? = some y := by
      rw [Array.getElem?_eq_getElem hjb]; simp [y]
    simp only [toArray_set_getElem?]
    by_cases hA : i + 1 ≤ p ∧ p ≤ j - 1
    · have hB : i ≤ p ∧ p ≤ j := by lia
      have e : i + 1 + (j - 1) - p = i + j - p := by lia
      have h3 : ¬ j = i + j - p := by lia
      have h4 : ¬ i = i + j - p := by lia
      simp only [hA, hB, e, h3, h4, and_self, ↓reduceIte]
    · by_cases hpj : p = j
      · rw [hpj]
        have hA' : ¬(i + 1 ≤ j ∧ j ≤ j - 1) := by lia
        have hB' : i ≤ j ∧ j ≤ j := by lia
        have e : i + j - j = i := by lia
        simp only [hA', hB', e, and_self, ↓reduceIte, hx]
      · by_cases hpi : p = i
        · rw [hpi]
          have hA' : ¬(i + 1 ≤ i ∧ i ≤ j - 1) := by lia
          have hB' : i ≤ i ∧ i ≤ j := by lia
          have e : i + j - i = j := by lia
          have h3 : ¬ j = i := by lia
          simp only [hA', hB', e, h3, and_self, ↓reduceIte, hy]
        · have hB : ¬ (i ≤ p ∧ p ≤ j) := by lia
          have h3 : ¬ j = p := by lia
          have h4 : ¬ i = p := by lia
          simp only [hA, hB, h3, h4, ↓reduceIte]
  | case2 i j hj b hb h =>
    split
    · rw [show i + j - p = p by lia]
    · rfl

theorem seg_reverseLoop {sz lo n : Nat} (hj : lo + n - 1 < sz) (b : Buf α) (hb : size b = sz)
    (hn : 0 < n) (hsz : lo + n ≤ size b) :
    seg (toArray (reverseLoop lo (lo + n - 1) hj b hb).1) lo n = (seg (toArray b) lo n).reverse := by
  have hl : (seg (toArray b) lo n).length = n := length_seg (by rw [← size_eq]; exact hsz)
  apply List.ext_getElem?
  intro k
  rw [getElem?_seg]
  by_cases hk : k < n
  · have h1 : lo ≤ lo + k ∧ lo + k ≤ lo + n - 1 := by lia
    have h2 : n - 1 - k < n := by lia
    rw [reverseLoop_spec _ _ _ _ _ (by lia), List.getElem?_reverse (by rw [hl]; exact hk), hl,
      getElem?_seg]
    simp only [hk, h1, h2, and_self, ↓reduceIte]
    congr 1
    lia
  · simp only [hk, ↓reduceIte]
    rw [List.getElem?_eq_none (by rw [List.length_reverse, hl]; lia)]

theorem sortSeg'_spec (le : α → α → Bool) (lawful : Bool) (hlaw : lawful = true → IsTotalPreorder le)
    (s sz lo n : Nat) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) :
    (∀ p, (p < lo ∨ lo + n ≤ p) → (p < s ∨ s + (n + 1) / 2 ≤ p) →
      (toArray (sortSeg' le lawful s sz lo n hn hsn b hb).1)[p]? = (toArray b)[p]?) ∧
    seg (toArray (sortSeg' le lawful s sz lo n hn hsn b hb).1) lo n =
      (seg (toArray b) lo n).mergeSort le := by
  unfold sortSeg'
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨htrans, _⟩ := hlaw hc.1
    refine ⟨fun _ _ _ => rfl, ?_⟩
    have hp := chainLe_pairwise le htrans b (lo + n) _ lo hc.2
    rw [show lo + n - lo = n by lia] at hp
    exact (List.mergeSort_of_pairwise hp).symm
  · split
    · rename_i _ hc
      obtain ⟨hn0, hc⟩ := hc
      simp only [Bool.and_eq_true] at hc
      have hl := hlaw hc.1
      have hp := chainGt_pairwise le hl b (lo + n) _ lo hc.2
      rw [show lo + n - lo = n by lia] at hp
      refine ⟨fun p hp1 _ => ?_, ?_⟩
      · rw [reverseLoop_spec _ _ _ _ _ (by lia)]
        simp only [show ¬(lo ≤ p ∧ p ≤ lo + n - 1) by lia, ↓reduceIte]
      · rw [List.mergeSort_eq_reverse hl.1 hl.2 hp]
        exact seg_reverseLoop _ b hb hn0 (by lia)
    · split
      · exact sortSeg_spec le lawful hlaw ..
      · have := sortSmall_spec le sz lo n (by lia) b hb (by lia)
        exact ⟨fun p hp _ => this.1 p hp, this.2⟩

/-- `sortSegs` sorts segment `q` of length `L`, at position `q * L`, for the comparison
`le (q * L)`, for every `q < cnt`. -/
theorem sortSegs_spec (le : Nat → α → α → Bool) (lawful : Bool)
    (hlaw : lawful = true → ∀ o, IsTotalPreorder (le o)) (s sz cnt L : Nat) (hs : cnt * L ≤ s)
    (hsz : s + (L + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) (q : Nat) (hq : q < cnt) :
    seg (toArray (sortSegs le lawful s sz cnt L hs hsz b hb).1) (q * L) L =
      (seg (toArray b) (q * L) L).mergeSort (le (q * L)) := by
  unfold sortSegs
  rw [ufold_eq_fold]
  refine (Nat.fold_induction (n := cnt) _ (⟨b, hb⟩ : {c : Buf α // size c = sz})
    (fun k (c : {c : Buf α // size c = sz}) =>
      (∀ q, q < k →
        seg (toArray c.1) (q * L) L = (seg (toArray b) (q * L) L).mergeSort (le (q * L))) ∧
      (∀ p, k * L ≤ p → p < s → (toArray c.1)[p]? = (toArray b)[p]?))
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ ?_).1 q hq
  intro k hk c ⟨ih1, ih2⟩
  have hkL : k * L + L ≤ s := by
    have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this; lia
  have h := sortSeg'_spec (le (k * L)) lawful (fun hl => hlaw hl _) s sz (k * L) L hkL hsz c.1 c.2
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
  laneA_eq_seg (w := toArray w) (by rw [← size_eq]; have := Nat.mul_add_mul_add_le_mul_mul (inner := L) hq hr; lia)
    (fun _ hk => getElem?_scatterLanes outer L inner w hw hq hr hk)

theorem laneA_prefixBuf (w : Buf α) (N : Nat) (h : N ≤ size w) {outer L q r : Nat}
    (hN : outer * L ≤ N) (hq : q < outer) (hr : r < 1) :
    laneA (toArray (prefixBuf w N h)) L 1 q r = seg (toArray w) ((q * 1 + r) * L) L := by
  have hr0 : r = 0 := by lia
  subst hr0
  have hb := Nat.mul_add_mul_add_le_mul_mul (inner := L) hq hr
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
  have hpl := Nat.mul_add_mul_add_le_mul_mul (inner := L)
    (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)) (Nat.mod_lt p (by lia : 0 < inner))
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
  have hpl := Nat.mul_add_mul_add_le_mul_mul (n := 1) (inner := L) hp Nat.zero_lt_one
  simp only [Nat.mul_one, Nat.add_zero] at hpl hb hp
  rw [← List.map_id (laneA _ _ _ _ _)]
  refine seg_eq_laneA id (by rw [← size_eq, size_pushN]; lia) (fun k hk => ?_)
  rw [getElem?_pushN_of_lt _ _ _ _ (by lia), Option.map_id, Nat.div_one, Nat.mod_one, lanePos_one]
  rfl

/-- `sortLanes` sorts every lane with `List.mergeSort`. -/
theorem laneA_sortLanes (le : α → α → Bool) (lawful : Bool) (hlaw : lawful = true → IsTotalPreorder le)
    (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) {q r : Nat} (hq : q < outer) (hr : r < inner) :
    laneA (toArray (sortLanes le lawful outer L inner b hb)) L inner q r =
      (laneA (toArray b) L inner q r).mergeSort le := by
  have hp := Nat.mul_add_lt_mul_of_lt_of_lt' hq hr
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
        sortSegs_spec _ _ (fun hl _ => hlaw hl) _ _ _ _ _ _ _ _ _ hp, seg_pushN_one _ hb _ _ hp,
        Nat.mul_add_div_of_lt hr,
        Nat.mul_add_mod_of_lt hr]
    · rw [laneA_scatterLanes _ _ _ _ _ hq hr,
        sortSegs_spec _ _ (fun hl _ => hlaw hl) _ _ _ _ _ _ _ _ _ hp,
        seg_pushN_gatherLanes _ _ _ _ _ _ _ hp, Nat.mul_add_div_of_lt hr, Nat.mul_add_mod_of_lt hr]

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
  have hpl := Nat.mul_add_mul_add_le_mul_mul (inner := L)
    (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)) (Nat.mod_lt p (by lia : 0 < inner))
  rw [Nat.mul_comm (p / inner), Nat.div_add_mod] at hpl
  have hg : size (gatherLanes outer L inner b hb) = outer * inner * L := by
    rw [gatherLanes, size_ofFn2']
  rw [← List.map_id (laneA _ _ _ _ _)]
  refine seg_eq_laneA id (by rw [← size_eq, hg]; lia) (fun k hk => ?_)
  rw [getElem?_gatherLanes _ _ _ _ _ hp hk, Option.map_id]
  rfl

theorem seg_one {outer L : Nat} (b : Buf α) (hb : size b = outer * L * 1) {p : Nat}
    (hp : p < outer * 1) : seg (toArray b) (p * L) L = laneA (toArray b) L 1 (p / 1) (p % 1) := by
  have hpl := Nat.mul_add_mul_add_le_mul_mul (n := 1) (inner := L) hp Nat.zero_lt_one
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
  rw [List.filterMap_congr_left (g := some) (fun k hk => ?_), List.filterMap_some]
  have hk := List.mem_range.1 hk
  have hlt : p * L + k < cnt * L := by lia
  rw [toArray_ofFn2, Array.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- The second components of a segment of a buffer of pairs (`Storage.pair`). -/
theorem seg_snd_pair {β : Type v} [Storage β] (w : PairBuf α β) (lo n : Nat) :
    seg (toArray w.snd) lo n = (@seg (α × β) (@toArray _ (pair α β) w) lo n).map Prod.snd := by
  have h : (toArray w.fst).size = (toArray w.snd).size := by
    rw [← size_eq, ← size_eq, w.size_eq]
  change _ = (seg ((toArray w.fst).zip (toArray w.snd)) lo n).map Prod.snd
  rw [seg_zip, List.map_snd_zip (Nat.le_of_eq (length_seg_eq h lo n).symm)]

/-! #### The kernels on buffers of pairs are the generic kernels on `Storage.pair` -/

section Pairs

variable {β : Type v} [Storage β]

theorem copyLoopP_eq {sz : Nat} (src dst stop : Nat) (hstop : stop ≤ sz)
    (hd : dst + (stop - src) ≤ sz) (b : PairBuf α β) (hb : size b.fst = sz) :
    copyLoopP src dst stop hstop hd b hb =
      @copyLoop (α × β) (pair α β) sz src dst stop hstop hd b hb := by
  fun_induction copyLoopP src dst stop hstop hd b hb
  · rename_i h ih
    rw [ih]
    conv => rhs; unfold copyLoop
    simp only [h, ↓reduceDIte]
    rfl
  · rename_i h
    conv => rhs; unfold copyLoop
    simp only [h, ↓reduceDIte]

theorem mergeGoP_eq (le : α → α → Bool) (sz el er : Nat) (hel : el ≤ sz) (her : er ≤ sz)
    (pl pr po : Nat) (hpo : po + (el - pl) = pr) (hpl : pl ≤ el) (hpr : pr ≤ er) (b : PairBuf α β)
    (hb : size b.fst = sz) :
    mergeGoP le sz el er hel her pl pr po hpo hpl hpr b hb =
      @mergeGo (α × β) (pair α β) (fun p q => le p.1 q.1) sz el er hel her pl pr po hpo hpl hpr b hb := by
  fun_induction mergeGoP le sz el er hel her pl pr po hpo hpl hpr b hb
  · rename_i h1 _ _ h2 _ hle ih
    rw [ih]
    conv => rhs; unfold mergeGo
    simp only [h1, h2, ↓reduceDIte]
    split
    · rfl
    · rename_i h; exact absurd hle h
  · rename_i h1 _ _ h2 _ hle ih
    rw [ih]
    conv => rhs; unfold mergeGo
    simp only [h1, h2, ↓reduceDIte]
    split
    · rename_i h; exact absurd h hle
    · rfl
  · rename_i h1 _ h2
    conv => rhs; unfold mergeGo
    simp only [h1, h2, ↓reduceDIte]
    exact copyLoopP_eq ..
  · rename_i h1 _
    conv => rhs; unfold mergeGo
    simp only [h1, ↓reduceDIte]

theorem sortSmallP_eq (le : α → α → Bool) (sz lo n : Nat) (hlo : lo + n ≤ sz) (b : PairBuf α β)
    (hb : size b.fst = sz) :
    sortSmallP le sz lo n hlo b hb =
      @sortSmall (α × β) (pair α β) (fun p q => le p.1 q.1) sz lo n hlo b hb := by
  rfl

theorem scanLeP_eq (le : α → α → Bool) (b : PairBuf α β) (y : α × β) (e : Nat)
    (he : e ≤ size b.fst) (i : Nat) :
    scanLeP le b y e he i = @scanLe (α × β) (pair α β) (fun p q => le p.1 q.1) b y e he i := by
  fun_induction scanLeP le b y e he i
  · rename_i h hle ih
    rw [ih]
    conv => rhs; unfold scanLe
    simp only [h, ↓reduceDIte]
    split
    · rfl
    · rename_i h'; exact absurd hle h'
  · rename_i h hle
    conv => rhs; unfold scanLe
    simp only [h, ↓reduceDIte]
    split
    · rename_i h'; exact absurd h' hle
    · rfl
  · rename_i h
    conv => rhs; unfold scanLe
    simp only [h, ↓reduceDIte]

theorem mergeHalvesP_eq (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (c : PairBuf α β) (hc : size c.fst = sz) :
    mergeHalvesP le lawful s sz lo n h4 hn hsn c hc =
      @mergeHalves (α × β) (pair α β) (fun p q => le p.1 q.1) lawful s sz lo n h4 hn hsn c hc := by
  unfold mergeHalvesP mergeHalves mergeFromP mergeFrom
  dsimp only
  split <;> split
  · rfl
  · rename_i h h'; exact absurd h h'
  · rename_i h h'; exact absurd h' h
  · simp only [scanLeP_eq, copyLoopP_eq, mergeGoP_eq]
    rfl

theorem sortSegP_eq (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (b : PairBuf α β) (hb : size b.fst = sz) :
    sortSegP le lawful s sz lo n h4 hn hsn b hb =
      @sortSeg (α × β) (pair α β) (fun p q => le p.1 q.1) lawful s sz lo n h4 hn hsn b hb := by
  induction n using Nat.strongRecOn generalizing lo b with
  | _ n ih =>
  have ih1 := ih ((n + 1) / 2) (by lia)
  have ih2 := ih (n - (n + 1) / 2) (by lia)
  rw [sortSegP]
  conv => rhs; unfold sortSeg
  dsimp only
  by_cases h1 : 4 ≤ (n + 1) / 2 <;> by_cases h2 : 4 ≤ n - (n + 1) / 2 <;>
    simp only [h1, h2, ↓reduceDIte, ih1, ih2, sortSmallP_eq, mergeHalvesP_eq]

theorem chainLe_pair (le : α → α → Bool) (b : PairBuf α β) (e : Nat) (he : e ≤ size b.fst)
    (i : Nat) :
    chainLe le b.fst e he i = @chainLe (α × β) (pair α β) (fun p q => le p.1 q.1) b e he i := by
  fun_induction chainLe le b.fst e he i
  · rename_i h ih
    rw [ih]
    conv => rhs; unfold chainLe
    simp only [h, ↓reduceDIte]
    rfl
  · rename_i h
    conv => rhs; unfold chainLe
    simp only [h, ↓reduceDIte]

theorem chainGt_pair (le : α → α → Bool) (b : PairBuf α β) (e : Nat) (he : e ≤ size b.fst)
    (i : Nat) :
    chainGt le b.fst e he i = @chainGt (α × β) (pair α β) (fun p q => le p.1 q.1) b e he i := by
  fun_induction chainGt le b.fst e he i
  · rename_i h ih
    rw [ih]
    conv => rhs; unfold chainGt
    simp only [h, ↓reduceDIte]
    rfl
  · rename_i h
    conv => rhs; unfold chainGt
    simp only [h, ↓reduceDIte]

theorem reverseLoopP_eq {sz : Nat} (i j : Nat) (hj : j < sz) (b : PairBuf α β)
    (hb : size b.fst = sz) :
    reverseLoopP i j hj b hb = @reverseLoop (α × β) (pair α β) sz i j hj b hb := by
  fun_induction reverseLoopP i j hj b hb
  · rename_i h _ _ ih
    rw [ih]
    conv => rhs; unfold reverseLoop
    simp only [h, ↓reduceDIte]
    rfl
  · rename_i h
    conv => rhs; unfold reverseLoop
    simp only [h, ↓reduceDIte]

theorem sortSegsP_eq (le : α → α → Bool) (lawful : Bool) (s sz cnt L : Nat)
    (hs : cnt * L ≤ s) (hsz : s + (L + 1) / 2 ≤ sz) (b : PairBuf α β) (hb : size b.fst = sz) :
    sortSegsP le lawful s sz cnt L hs hsz b hb =
      @sortSegs (α × β) (pair α β) (fun _ p q => le p.1 q.1) lawful s sz cnt L hs hsz b hb := by
  unfold sortSegsP sortSegs sortSegP' sortSeg'
  congr 1
  funext p hp c
  simp only [chainLe_pair, chainGt_pair, reverseLoopP_eq, sortSegP_eq, sortSmallP_eq]

end Pairs

/-- `argsortLanes` gives `argsortList` of every lane. -/
theorem laneA_argsortLanes (le : α → α → Bool) (lawful : Bool)
    (hlaw : lawful = true → IsTotalPreorder le) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) {q r : Nat} (hq : q < outer) (hr : r < inner) :
    laneA (toArray (argsortLanes le lawful outer L inner b hb)) L inner q r =
      argsortList le (laneA (toArray b) L inner q r) := by
  have hp1 := Nat.mul_add_mul_add_le_mul_mul (inner := L) hq hr
  have hp := Nat.mul_add_lt_mul_of_lt_of_lt' hq hr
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
    -- The sorted pairs of lane `p = q * inner + r`, from the gathered entries `v`.
    have key : ∀ (v : Buf α) (hv : size v = size b)
        (hlane : seg (toArray (pushN v (get b 0 (by lia)) ((L + 1) / 2))) ((q * inner + r) * L) L =
          laneA (toArray b) L inner q r) (hw0 : _),
        seg (toArray (sortSegsP le lawful (size b)
          (size b + (L + 1) / 2) (outer * inner) L (Nat.le_of_eq (by rw [hb, Nat.mul_right_comm]))
          (Nat.le_refl _)
          ⟨pushN v (get b 0 (by lia)) ((L + 1) / 2),
            pushN (ofFn2 (outer * inner) L (fun _ _ => ()) (fun _ k _ => k)) 0 ((L + 1) / 2), hw0⟩
          (by rw [size_pushN, hv])).1.snd) ((q * inner + r) * L) L =
        argsortList le (laneA (toArray b) L inner q r) := by
      intro v hv hlane hw0
      have hlen : (laneA (toArray b) L inner q r).length = L := by
        rw [← hlane]
        refine length_seg ?_
        rw [← size_eq, size_pushN, hv, hb, Nat.mul_right_comm]
        exact Nat.le_trans hp1 (Nat.le_add_right _ _)
      have hlaw' : lawful = true → ∀ o : Nat, IsTotalPreorder (fun p q : α × Nat => le p.1 q.1) :=
        fun hl _ => ⟨fun a b c h1 h2 => (hlaw hl).1 a.1 b.1 c.1 h1 h2, fun a b => (hlaw hl).2 a.1 b.1⟩
      rw [sortSegsP_eq, seg_snd_pair, @sortSegs_spec (α × Nat) (pair α Nat) _ _ hlaw' _ _ _ _ _ _ _ _ _ hp]
      change (List.mergeSort (seg ((toArray (pushN v _ _)).zip (toArray (pushN _ 0 _))) _ L) _).map _ = _
      rw [seg_zip, hlane, seg_pushN_ofFn2_range _ _ _ hp,
        argsortList_eq_zip_range le _ hlen]
    split
    · rename_i hi
      subst hi
      rw [laneA_prefixBuf _ _ _ (by rw [hb, Nat.mul_one]; exact Nat.le_refl _) hq hr]
      exact key b rfl (by rw [seg_pushN_one b hb _ _ hp, Nat.mul_add_div_of_lt hr,
        Nat.mul_add_mod_of_lt hr]) _
    · rename_i hi
      rw [laneA_scatterLanes _ _ _ _ _ hq hr]
      exact key _ (by unfold gatherLanes; rw [size_ofFn2', hb, Nat.mul_right_comm])
        (by rw [seg_pushN_gatherLanes _ _ _ _ _ _ _ hp, Nat.mul_add_div_of_lt hr,
        Nat.mul_add_mod_of_lt hr]) _

/-- `argsortLanes` on a single lane, the whole buffer, is `argsortList` of its entries. -/
theorem toList_argsortLanes_one (le : α → α → Bool) (lawful : Bool)
    (hlaw : lawful = true → IsTotalPreorder le) (n : Nat) (b : Buf α) (hb : size b = 1 * n * 1) :
    (toArray (argsortLanes le lawful 1 n 1 b hb)).toList = argsortList le (toArray b).toList := by
  have h := laneA_argsortLanes le lawful hlaw 1 n 1 b hb Nat.zero_lt_one Nat.zero_lt_one
  rwa [laneA_flat _ (by rw [← size_eq, size_argsortLanes, hb]; simp),
    laneA_flat _ (by rw [← size_eq, hb]; simp)] at h

end Storage

end Numeric
