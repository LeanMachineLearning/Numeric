/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Edit
public import Numeric.Spec.NDArray.AdvancedIndex
public import Numeric.Spec.NDArray.Join
public import Numeric.Spec.NDArray.Manipulation
public import Numeric.Spec.NDArray.Sort
import all Numeric.NDArray.Edit
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Join
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Dims

/-!
# Properties of `Numeric.NDArray.Edit`

## `append` and `delete`

Along an axis `k` (without an axis, both work on the flattened array: `append?_none_eq`,
`delete?_none`, `deleteMask?_none`):

* `append?`: `isSome_append?_iff` (the shapes agree outside `k`), `shape_append?`,
  `getElem_append?` (the entries of `a`, then those of `v` along `k`); without an axis, the entries
  of `a` then those of `v` in row-major order (`append?_none_eq`).
* `delete?`: `isSome_delete?_iff` (the positions lie in `[-N, N)`), `shape_delete?`,
  `getElem_delete?`: the entry at `j` is the entry of `a` at the `j[k]`-th remaining position
  `deleteKeep`, the positions that are not deleted (`mem_deleteKeep`) in increasing order
  (`pairwise_deleteKeep`).
* `deleteMask?`: the same with the positions where the mask is false (`isSome_deleteMask?_iff`,
  `shape_deleteMask?`, `getElem_deleteMask?`, `maskKeep`, `mem_maskKeep`, `pairwise_maskKeep`).

## `insert`

Without an axis, `insert?` works on the flattened array (`insert?_none`). Along an axis `k` of
length `N`, for each kind of position, a theorem says when `insert?` succeeds, one gives the shape of
the result, and one gives each of its entries:

* a scalar position `i` (`isSome_insert?_scalar_iff`, `shape_insert?_scalar`,
  `getElem_insert?_scalar`): the entries of `a` before `wrapIndex N i`, then the values, padded with
  leading axes of length `1` to the axes of `a`, with their first axis moved to `k` and broadcast to
  their block, then the other entries of `a`;
* a list of one position (`isSome_insert?_single_iff`, `shape_insert?_single`,
  `getElem_insert?_single`): the same, without moving an axis of the values;
* a list of positions of another length (`isSome_insert?_list_iff`, `shape_insert?_list`,
  `getElem_insert?_list`): the `r`-th value at position `pos[r]` of the result, where `pos` are the
  positions shifted by their rank in a stable sort (`insertPositions`, `getElem_of_insertPositions`,
  `isSome_insertPositions_iff`, with `stableRank` and `idxOf_argsortList`); when
  positions coincide, the last value wins (`lastIdxOf?_eq_some_iff`), and NumPy broadcasts `a`, which
  must then have one entry along the axis; the entries of `a` fill the other positions in order.

The values broadcast to their block as in NumPy's assignment: the entry at `b` is the entry of the
values at `assignSource v.shape b` (`getElem_of_insertValues`). The building blocks are
`insertAssemble`, the `take` of the concatenation of `a` and the values at the positions
`insertTable` (`insertTable_eq`, `getElem_of_insertAssemble`), and the concatenation of two arrays
(`getElem_concat_pair`).
-/

public section

universe u

namespace Numeric

open Shape

theorem mem_deleteKeep {n : Nat} {obj : List Int} {p : Nat} :
    p ∈ deleteKeep n obj ↔ p < n ∧ ∀ i ∈ obj, wrapIndex n i ≠ p := by
  simp [deleteKeep]

theorem pairwise_deleteKeep (n : Nat) (obj : List Int) : (deleteKeep n obj).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_maskKeep {mask : List Bool} {p : Nat} :
    p ∈ maskKeep mask ↔ ∃ h : p < mask.length, mask[p] = false := by
  simp only [maskKeep, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨h, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] using hm⟩
  · rintro ⟨h, hm⟩
    exact ⟨h, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] using hm⟩

theorem pairwise_maskKeep (mask : List Bool) : (maskKeep mask).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

@[simp] theorem shape_keepIndices (keep : List Nat) : (keepIndices keep).shape = [keep.length] := by
  rfl

/-- The `r`-th position of the index array is the `r`-th kept position. -/
theorem getElem_keepIndices (keep : List Nat) (r : Nat) (h : InBounds [r] (keepIndices keep).shape) :
    (keepIndices keep)[[r]] = ((keep[r]'(by simpa [InBounds] using h) : Nat) : Int) := by
  rw [NDArray.getElem_eq_toArray]
  simp [keepIndices, NDArray.toArray_ofArray, flatIndex]


/-! ### `insert` -/

/-- The source of position `p` of the result of `insert`: `N + r` for the last inserted value `r`
at `p`, otherwise the number of earlier positions that are not insertion positions (the next entry
of `a`), or `0` if positions coincide (NumPy then broadcasts the only entry of `a`). -/
@[expose] def insertSource (N : Nat) (pos : List Nat) (p : Nat) : Nat :=
  match NDArray.lastIdxOf? p pos with
  | some r => N + r
  | none => if pos.Nodup then ((List.range p).filter fun q => q ∉ pos).length else 0

theorem lastIdxOf?_eq_none_iff {p : Nat} {pos : List Nat} :
    NDArray.lastIdxOf? p pos = none ↔ p ∉ pos := by
  simp only [NDArray.lastIdxOf?, Option.map_eq_none_iff, List.getLast?_eq_none_iff,
    List.filter_eq_nil_iff, beq_iff_eq]
  constructor
  · intro h hp
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hp
    exact h (p, i) (List.mem_zipIdx_iff_getElem?.2 (by simp [← he, List.getElem?_eq_getElem hi])) rfl
  · intro h x hx he
    apply h
    obtain ⟨hi, hx1⟩ := List.mem_zipIdx' hx
    rw [← he, hx1]
    exact List.getElem_mem hi

theorem foldl_insertTable (N : Nat) (pos : List Nat) : ∀ m : Nat,
    (List.range m).foldl (NDArray.insertStep N pos) ([], 0) =
      ((List.range m).map (insertSource N pos), ((List.range m).filter fun q => q ∉ pos).length)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_insertTable N pos m]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil,
      List.filter_append, List.filter_cons, List.filter_nil, insertSource, NDArray.insertStep]
    cases h : NDArray.lastIdxOf? m pos with
    | some r =>
      have hm : m ∈ pos := by
        by_cases hm : m ∈ pos
        · exact hm
        · rw [lastIdxOf?_eq_none_iff.2 hm] at h; cases h
      simp [hm]
    | none =>
      have hm : m ∉ pos := lastIdxOf?_eq_none_iff.1 h
      by_cases hn : pos.Nodup <;> simp [hm, hn]

/-- Position `p` of the result of `insert` comes from position `insertSource N pos p` of the
concatenation of `a` and the inserted values. -/
theorem insertTable_eq (N : Nat) (pos : List Nat) :
    NDArray.insertTable N pos = (List.range (N + pos.length)).map (insertSource N pos) := by
  unfold NDArray.insertTable
  rw [foldl_insertTable]

@[simp] theorem length_insertTable (N : Nat) (pos : List Nat) :
    (NDArray.insertTable N pos).length = N + pos.length := by
  simp [insertTable_eq]

theorem lastIdxOf?_append_singleton (p x : Nat) (l : List Nat) :
    NDArray.lastIdxOf? p (l ++ [x]) = if x = p then some l.length else NDArray.lastIdxOf? p l := by
  unfold NDArray.lastIdxOf?
  rw [List.zipIdx_append]
  by_cases hx : x = p
  · simp [hx, List.filter_append]
  · simp [hx, List.filter_append]

/-! ### Ranks in a stable sort -/

theorem getD_eq_getElem_of_lt {β : Type u} {l : List β} {i : Nat} {d : β} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The rank of entry `j` of `xs` in a stable sort: the number of entries smaller than `xs[j]`, plus
the number of earlier entries equal to it. -/
@[expose] def stableRank (xs : List Int) (j : Nat) : Nat :=
  ((List.range xs.length).filter fun j' =>
    xs.getD j' 0 < xs.getD j 0 ∨ (xs.getD j' 0 = xs.getD j 0 ∧ j' < j)).length

theorem idxOf_lt_of_pair_sublist {x y : Nat} : {l : List Nat} → l.Nodup → [x, y].Sublist l →
    l.idxOf x < l.idxOf y
  | [], _, h => by simp at h
  | a :: l, hnd, h => by
    have ha : a ∉ l := (List.nodup_cons.1 hnd).1
    cases h with
    | cons _ h =>
      have hx : x ∈ l := h.subset (by simp)
      have hy : y ∈ l := h.subset (by simp)
      have hxa : a ≠ x := fun e => ha (e ▸ hx)
      have hya : a ≠ y := fun e => ha (e ▸ hy)
      simp only [List.idxOf_cons, beq_iff_eq, hxa, hya, ↓reduceIte]
      have := idxOf_lt_of_pair_sublist (List.nodup_cons.1 hnd).2 h
      lia
    | cons_cons _ h =>
      have hy : y ∈ l := h.subset (by simp)
      have hya : x ≠ y := fun e => ha (e ▸ hy)
      simp only [List.idxOf_cons, beq_iff_eq, hya, ↓reduceIte, BEq.rfl]
      lia

theorem take_idxOf_eq_filter : {l : List Nat} → l.Nodup → (c : Nat) →
    l.take c = l.filter fun x => l.idxOf x < c
  | [], _, _ => by simp
  | a :: l, hnd, 0 => by
    simp only [List.take_zero]
    symm
    rw [List.filter_eq_nil_iff]
    intro x _
    simp
  | a :: l, hnd, c + 1 => by
    have ha : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.take_succ_cons, List.filter_cons, List.idxOf_cons_self, Nat.zero_lt_succ,
      decide_true, ↓reduceIte, List.cons.injEq, true_and]
    rw [take_idxOf_eq_filter (List.nodup_cons.1 hnd).2 c]
    apply List.filter_congr
    intro x hx
    have hxa : a ≠ x := fun e => ha (e ▸ hx)
    simp only [List.idxOf_cons, beq_iff_eq, hxa, ↓reduceIte, decide_eq_decide]
    lia

/-- `argsortList` is a stable sort: the position of `j` in it is its rank `stableRank`. -/
theorem idxOf_argsortList (xs : List Int) {j : Nat} (hj : j < xs.length) :
    (argsortList (fun x y => decide (x ≤ y)) xs).idxOf j = stableRank xs j := by
  have trans : ∀ a b c : Int, decide (a ≤ b) = true → decide (b ≤ c) = true → decide (a ≤ c) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; lia
  have total : ∀ a b : Int, (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; lia
  generalize ho : argsortList (fun x y => decide (x ≤ y)) xs = o
  have hperm : o.Perm (List.range xs.length) := ho ▸ argsortList_perm _ xs
  have hnd : o.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hmem : ∀ x, x ∈ o ↔ x < xs.length := fun x => by rw [hperm.mem_iff, List.mem_range]
  have hlen : o.length = xs.length := by rw [hperm.length_eq, List.length_range]
  -- The entries of `xs` along `o` are sorted.
  have hsorted : ∀ (i i' : Nat) (hi : i < o.length) (hi' : i' < o.length), i < i' →
      xs.getD o[i] 0 ≤ xs.getD o[i'] 0 := by
    intro i i' hi hi' hii'
    have h1 := getElem_getElem_argsortList (fun x y => decide (x ≤ y)) xs (k := i) (by rw [ho]; exact hi)
    have h2 := getElem_getElem_argsortList (fun x y => decide (x ≤ y)) xs (k := i') (by rw [ho]; exact hi')
    have hs := (List.pairwise_mergeSort trans total xs).rel_getElem_of_lt (by simp; lia)
      (by simp; lia) hii'
    simp only [decide_eq_true_eq] at hs
    subst ho
    rw [getD_eq_getElem_of_lt (argsortList_lt _ _ (by simpa using hi)),
      getD_eq_getElem_of_lt (argsortList_lt _ _ (by simpa using hi')), h1, h2]
    exact hs
  -- The order of two positions in `o`.
  have key : ∀ j1 j2 : Nat, j1 < xs.length → j2 < xs.length → j1 ≠ j2 →
      (xs.getD j1 0 < xs.getD j2 0 ∨ (xs.getD j1 0 = xs.getD j2 0 ∧ j1 < j2)) →
      o.idxOf j1 < o.idxOf j2 := by
    intro j1 j2 hj1 hj2 hne hR
    have hi := List.idxOf_lt_length_of_mem ((hmem j1).2 hj1)
    have hi' := List.idxOf_lt_length_of_mem ((hmem j2).2 hj2)
    have e1 : o[o.idxOf j1] = j1 := List.getElem_idxOf hi
    have e2 : o[o.idxOf j2] = j2 := List.getElem_idxOf hi'
    rcases Nat.lt_or_ge j1 j2 with hlt | hge
    · by_cases hle : xs.getD j1 0 ≤ xs.getD j2 0
      · have := sublist_argsortList (fun x y => decide (x ≤ y)) xs trans total hlt hj2
          (by rw [← getD_eq_getElem_of_lt hj2, ← getD_eq_getElem_of_lt (by lia)]; simpa using hle)
        rw [ho] at this
        exact idxOf_lt_of_pair_sublist hnd this
      · rcases hR with hR | hR <;> lia
    · have hR' : xs.getD j1 0 < xs.getD j2 0 := by rcases hR with hR | hR <;> lia
      rcases Nat.lt_or_ge (o.idxOf j1) (o.idxOf j2) with h | h
      · exact h
      · rcases Nat.lt_or_eq_of_le h with h | h
        · have := hsorted _ _ hi' hi h
          rw [e1, e2] at this
          lia
        · have : o.getD (o.idxOf j2) 0 = o.getD (o.idxOf j1) 0 := by rw [h]
          rw [getD_eq_getElem_of_lt hi, getD_eq_getElem_of_lt hi', e1, e2] at this
          exact absurd this.symm hne
  have hjo : o.idxOf j ≤ o.length := List.idxOf_le_length
  have htake := take_idxOf_eq_filter hnd (o.idxOf j)
  have hcount : (o.take (o.idxOf j)).length = o.idxOf j := by simp; lia
  rw [← hcount, htake, (hperm.filter _).length_eq]
  unfold stableRank
  congr 1
  apply List.filter_congr
  intro x hx
  rw [List.mem_range] at hx
  by_cases hxj : x = j
  · subst hxj
    simp
  · simp only [decide_eq_decide]
    constructor
    · intro h
      refine Classical.byContradiction fun hR => ?_
      have := key j x hj hx (Ne.symm hxj) (by lia)
      lia
    · exact key x j hx hj hxj

/-- `lastIdxOf? p pos` is the last position of `p` in `pos`. -/
theorem lastIdxOf?_eq_some_iff {p r : Nat} {pos : List Nat} :
    NDArray.lastIdxOf? p pos = some r ↔
      ∃ h : r < pos.length, pos[r] = p ∧ ∀ (r' : Nat) (h' : r' < pos.length), r < r' → pos[r'] ≠ p := by
  obtain ⟨m, rfl⟩ : ∃ m : List Nat, pos = m.reverse := ⟨pos.reverse, by simp⟩
  induction m generalizing r with
  | nil => simp [NDArray.lastIdxOf?]
  | cons x m ih =>
    rw [List.reverse_cons]
    generalize m.reverse = l at ih ⊢
    rw [lastIdxOf?_append_singleton]
    by_cases hx : x = p
    · simp only [hx, ↓reduceIte, Option.some.injEq, List.length_append, List.length_singleton]
      constructor
      · rintro rfl
        exact ⟨by lia, by simp, fun r' h' hr' => by lia⟩
      · rintro ⟨h, hr, hlast⟩
        rcases Nat.lt_or_ge r l.length with hrl | hrl
        · exact absurd (by simp) (hlast l.length (by simp) hrl)
        · lia
    · simp only [hx, ↓reduceIte, ih, List.length_append, List.length_singleton]
      constructor
      · rintro ⟨h, hr, hlast⟩
        refine ⟨by lia, by rw [List.getElem_append_left h]; exact hr, fun r' h' hr' => ?_⟩
        by_cases hr'l : r' < l.length
        · rw [List.getElem_append_left hr'l]; exact hlast r' hr'l hr'
        · have : r' = l.length := by lia
          subst this
          simpa using hx
      · rintro ⟨h, hr, hlast⟩
        have hrl : r < l.length := by
          rcases Nat.lt_or_ge r l.length with hrl | hrl
          · exact hrl
          · have : r = l.length := by lia
            subst this
            simp at hr
            exact absurd hr hx
        refine ⟨hrl, by rw [List.getElem_append_left hrl] at hr; exact hr, fun r' h' hr' => ?_⟩
        have := hlast r' (by lia) hr'
        rwa [List.getElem_append_left h'] at this

theorem lt_of_lastIdxOf?_eq_some {p r : Nat} {pos : List Nat} (h : NDArray.lastIdxOf? p pos = some r) :
    r < pos.length :=
  (lastIdxOf?_eq_some_iff.1 h).1

theorem getElem_of_lastIdxOf?_eq_some {p r : Nat} {pos : List Nat}
    (h : NDArray.lastIdxOf? p pos = some r) : pos[r]'(lt_of_lastIdxOf?_eq_some h) = p :=
  (lastIdxOf?_eq_some_iff.1 h).2.1

/-- For distinct positions in `[0, N + pos.length)`, the positions below `p` that are not among them
number fewer than `N` when `p` is not among them either. -/
theorem length_filter_range_not_mem_lt {N p : Nat} {pos : List Nat} (hnd : pos.Nodup)
    (hpos : ∀ q ∈ pos, q < N + pos.length) (hp : p < N + pos.length) (hpn : p ∉ pos) :
    ((List.range p).filter fun q => q ∉ pos).length < N := by
  have hperm : ((List.range (N + pos.length)).filter fun q => q ∈ pos).Perm pos := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd).2
    intro q
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hpos q h, h⟩⟩
  have htot := List.length_eq_countP_add_countP (fun q => decide (q ∈ pos))
    (l := List.range (N + pos.length))
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, hperm.length_eq,
    List.length_range] at htot
  have hsub : ((List.range (p + 1)).filter fun q => q ∉ pos).Sublist
      ((List.range (N + pos.length)).filter fun q => ¬ decide (q ∈ pos)) := by
    have := (List.range_sublist.2 (show p + 1 ≤ N + pos.length by lia)).filter
      (fun q => decide (q ∉ pos))
    simpa using this
  have hlen := hsub.length_le
  rw [List.range_succ, List.filter_append] at hlen
  simp [hpn] at hlen
  simp only [decide_not, decide_eq_true_eq] at htot hlen ⊢
  lia

theorem insertSource_lt {N p : Nat} {pos : List Nat} (hp : p < N + pos.length) :
    insertSource N pos p < N + pos.length := by
  unfold insertSource
  split
  · rename_i r h
    have := lt_of_lastIdxOf?_eq_some h
    lia
  · split
    · have := List.length_filter_le (fun q => decide (q ∉ pos)) (List.range p)
      simp only [List.length_range] at this
      lia
    · lia

/-- A position of the result of `insert` that is an insertion position takes the last value
inserted there. -/
theorem insertSource_of_mem {N p : Nat} {pos : List Nat} (hp : p ∈ pos) :
    insertSource N pos p = N + (NDArray.lastIdxOf? p pos).getD 0 ∧ N ≤ insertSource N pos p := by
  unfold insertSource
  cases h : NDArray.lastIdxOf? p pos with
  | none => exact absurd hp (lastIdxOf?_eq_none_iff.1 h)
  | some r => simp

/-- A position of the result of `insert` that is not an insertion position takes an entry of `a`:
the next one in order, or the only one when positions coincide. -/
theorem insertSource_of_not_mem {N p : Nat} {pos : List Nat} (hp : p ∉ pos) :
    insertSource N pos p = if pos.Nodup then ((List.range p).filter fun q => q ∉ pos).length else 0 := by
  unfold insertSource
  rw [lastIdxOf?_eq_none_iff.2 hp]

/-- When the distinct positions all lie below `p`, the positions below `p` that are not among them
number `p` minus their number. -/
theorem length_filter_range_not_mem_eq {p : Nat} {pos : List Nat} (hnd : pos.Nodup)
    (hpos : ∀ q ∈ pos, q < p) : ((List.range p).filter fun q => q ∉ pos).length = p - pos.length := by
  have hperm : ((List.range p).filter fun q => q ∈ pos).Perm pos := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd).2
    intro q
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hpos q h, h⟩⟩
  have htot := List.length_eq_countP_add_countP (fun q => decide (q ∈ pos)) (l := List.range p)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, hperm.length_eq,
    List.length_range] at htot
  simp only [decide_not, decide_eq_true_eq] at htot ⊢
  lia

theorem mem_map_range_add {idx m p : Nat} :
    p ∈ (List.range m).map (idx + ·) ↔ idx ≤ p ∧ p < idx + m := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨q, hq, rfl⟩; lia
  · rintro ⟨h1, h2⟩; exact ⟨p - idx, by lia, by lia⟩

theorem nodup_map_range_add (idx m : Nat) : ((List.range m).map (idx + ·)).Nodup :=
  List.pairwise_map.2 (List.nodup_range.imp fun h e => h (Nat.add_left_cancel e))

/-- The source of position `p` of the result of `insert` at the consecutive positions
`idx, …, idx + m - 1`: `p` before them, the value `p - idx` among them, `p - m` after them. -/
theorem insertSource_map_range_add (N idx m p : Nat) :
    insertSource N ((List.range m).map (idx + ·)) p =
      if p < idx then p else if p < idx + m then N + (p - idx) else p - m := by
  split
  · rename_i h1
    rw [insertSource_of_not_mem (by rw [mem_map_range_add]; lia)]
    simp only [nodup_map_range_add, ↓reduceIte]
    rw [List.filter_eq_self.2 (fun q hq => by
      simp only [List.mem_range] at hq
      simp only [mem_map_range_add, decide_eq_true_eq]
      lia), List.length_range]
  · split
    · rename_i h1 h2
      have hmem : p ∈ (List.range m).map (idx + ·) := by rw [mem_map_range_add]; lia
      rw [(insertSource_of_mem hmem).1]
      congr 1
      have : NDArray.lastIdxOf? p ((List.range m).map (idx + ·)) = some (p - idx) := by
        rw [lastIdxOf?_eq_some_iff]
        refine ⟨by simp; lia, by simp; lia, fun r' h' hr' => ?_⟩
        simp only [List.getElem_map, List.getElem_range]
        lia
      rw [this]; rfl
    · rename_i h1 h2
      rw [insertSource_of_not_mem (by rw [mem_map_range_add]; lia)]
      simp only [nodup_map_range_add, ↓reduceIte]
      rw [length_filter_range_not_mem_eq (nodup_map_range_add idx m) (fun q hq => by
        rw [mem_map_range_add] at hq; lia)]
      simp

theorem insertSource_lt_of_not_mem {N p : Nat} {pos : List Nat} (hnd : pos.Nodup ∨ N = 1)
    (hpos : ∀ q ∈ pos, q < N + pos.length) (hp : p < N + pos.length) (hpn : p ∉ pos) :
    insertSource N pos p < N := by
  rw [insertSource_of_not_mem hpn]
  split
  · rename_i hnd'
    exact length_filter_range_not_mem_lt hnd' hpos hp hpn
  · rename_i hnd'
    have : N = 1 := by simpa [hnd'] using hnd
    lia

namespace NDArray

variable {α : Type u} [Storage α]

theorem append?_none (a v : NDArray α) : a.append? v none = concat? [a.ravel, v.ravel] (some 0) := by
  rfl

theorem append?_some (a v : NDArray α) (ax : Int) : a.append? v (some ax) = concat? [a, v] (some ax) := by
  rfl

theorem deleteTarget_some (a : NDArray α) {ax : Int} {k : Nat} (h : normalizeAxis a.ndim ax = some k) :
    a.deleteTarget (some ax) = some ⟨a, k, normalizeAxis_lt h⟩ := by
  unfold deleteTarget
  dsimp only
  split
  · rename_i k' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'; rw [h] at h'; cases h'

/-- `delete` along an axis: the `take` of the remaining positions, if the positions are in range. -/
theorem delete?_eq (a : NDArray α) (obj : List Int) {ax : Int} {k : Nat}
    (h : normalizeAxis a.ndim ax = some k)
    (hv : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0) = true) :
    a.delete? obj (some ax) = some (a.take (keepIndices (deleteKeep (a.shape.getD k 0) obj)) k
      (normalizeAxis_lt h) (keepIndices_valid lt_of_mem_deleteKeep)) := by
  unfold delete?
  rw [deleteTarget_some a h]
  simp only [Option.bind_eq_bind, Option.bind_some, hv, ↓reduceIte]

/-- `delete` without an axis works on the flattened array. -/
theorem delete?_none_eq (a : NDArray α) (obj : List Int)
    (hv : obj.all (fun i => -(a.shape.size : Int) ≤ i && i < a.shape.size) = true) :
    a.delete? obj none = some (a.ravel.take (keepIndices (deleteKeep a.shape.size obj)) 0
      (by simp [ravel, flatten, reshape, ndim]) (keepIndices_valid (by
        intro p hp; simpa [ravel, flatten, reshape] using lt_of_mem_deleteKeep p hp))) := by
  unfold delete? deleteTarget
  have hv' : obj.all (fun i => -(a.ravel.shape.getD 0 0 : Int) ≤ i && i < a.ravel.shape.getD 0 0) =
      true := by simpa [ravel, flatten, reshape] using hv
  simp only [Option.bind_eq_bind, Option.bind_some, hv', ↓reduceIte]
  rfl

/-- `delete?` fails on a position out of range. -/
theorem delete?_eq_none (a : NDArray α) (obj : List Int) {ax : Int} {k : Nat}
    (h : normalizeAxis a.ndim ax = some k)
    (hv : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0) = false) :
    a.delete? obj (some ax) = none := by
  unfold delete?
  rw [deleteTarget_some a h]
  simp only [Option.bind_eq_bind, Option.bind_some, hv, Bool.false_eq_true, ↓reduceIte]

/-- `delete` with a mask along an axis: the `take` of the positions where the mask is false. -/
theorem deleteMask?_eq (a : NDArray α) (mask : List Bool) {ax : Int} {k : Nat}
    (h : normalizeAxis a.ndim ax = some k) (hm : mask.length = a.shape.getD k 0) :
    a.deleteMask? mask (some ax) = some (a.take (keepIndices (maskKeep mask)) k
      (normalizeAxis_lt h) (keepIndices_valid (hm ▸ lt_of_mem_maskKeep))) := by
  unfold deleteMask?
  rw [deleteTarget_some a h]
  simp only [Option.bind_eq_bind, Option.bind_some, hm, ↓reduceDIte]


/-- `insertAssemble` is the `take`, along the axis, of the concatenation of `a` and the values, at
the positions `insertTable`. -/
theorem insertAssemble_eq (arr V c : NDArray α) (k : Nat) (pos : List Nat)
    (hc : concat? [arr, V] (some (k : Int)) = some c) (hk : k < c.ndim)
    (h : IndicesIn (keepIndices (insertTable (arr.shape.getD k 0) pos)) (c.shape.getD k 0)) :
    insertAssemble arr V k pos = some (c.take (keepIndices (insertTable (arr.shape.getD k 0) pos))
      k hk h) := by
  unfold insertAssemble
  rw [hc]
  simp only [Option.bind_eq_bind, Option.bind_some, hk, h, ↓reduceDIte]

/-! ### Concatenating two arrays -/

theorem set_getD_self (j : List Nat) (k : Nat) : j.set k (j.getD k 0) = j := by
  by_cases hk : k < j.length
  · rw [getD_eq_getElem' hk, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by lia)

theorem getD_set_self {j : List Nat} {k : Nat} (hk : k < j.length) (x : Nat) :
    (j.set k x).getD k 0 = x := by
  rw [getD_eq_getElem' (by simpa using hk), List.getElem_set_self]

/-- A valid multi-index of `s.set k M` whose coordinate `k` is replaced by a position of the axis `k`
of `s` is a valid multi-index of `s`. -/
theorem _root_.Numeric.InBounds.set_of_set {s : Shape} {k M x : Nat} {j : List Nat}
    (hj : InBounds j (s.set k M)) (hx : x < s.getD k 0) : InBounds (j.set k x) s := by
  have := hj.set_set hx
  rwa [set_getD_self] at this

theorem _root_.Numeric.InBounds.of_set {s : Shape} {k M : Nat} {j : List Nat}
    (hj : InBounds j (s.set k M)) (hx : j.getD k 0 < s.getD k 0) : InBounds j s := by
  have := hj.set_of_set hx
  rwa [set_getD_self] at this

theorem getD_lt_of_inBounds_set {s : Shape} {k M : Nat} (hk : k < s.length) {j : List Nat}
    (hj : InBounds j (s.set k M)) : j.getD k 0 < M := by
  have := getD_lt_of_inBounds (by rw [List.length_set]; exact hk) hj
  rwa [getD_set_self hk] at this

theorem ConcatCompat.pair_shape {s t : Shape} {k : Nat} (h : ConcatCompat [s, t] k) :
    t = s.set k (t.getD k 0) := by
  have h2 : t.set k 0 = s.set k 0 := h.2 t (by simp)
  calc t = (t.set k 0).set k (t.getD k 0) := by rw [List.set_set, set_getD_self]
    _ = s.set k (t.getD k 0) := by rw [h2, List.set_set]

/-- The shape of the concatenation of two arrays along `k`: the shape of the first one, with the
sum of their lengths along `k`. -/
theorem shape_concat_pair (a b : NDArray α) (k : Nat) (h : ConcatCompat (shapes [a, b]) k) :
    (concat [a, b] k h).shape = a.shape.set k (a.shape.getD k 0 + b.shape.getD k 0) := by
  simp [concatShape, concatLengths, shapes]

theorem inBounds_concat_pair_left {a b : NDArray α} {k : Nat} {h : ConcatCompat (shapes [a, b]) k}
    {j : List Nat} (hj : InBounds j (concat [a, b] k h).shape) (hlt : j.getD k 0 < a.shape.getD k 0) :
    InBounds j a.shape := by
  rw [shape_concat_pair] at hj
  have := hj.set_set (k := k) hlt
  rwa [set_getD_self, set_getD_self] at this

theorem inBounds_concat_pair_right {a b : NDArray α} {k : Nat} {h : ConcatCompat (shapes [a, b]) k}
    {j : List Nat} (hj : InBounds j (concat [a, b] k h).shape) (hlt : ¬ j.getD k 0 < a.shape.getD k 0) :
    InBounds (j.set k (j.getD k 0 - a.shape.getD k 0)) b.shape := by
  have hk : k < a.shape.length := h.1
  rw [shape_concat_pair] at hj
  have hlt' := getD_lt_of_inBounds (by simpa using hk) hj
  rw [getD_set_self (by simpa using hk)] at hlt'
  have := hj.set_set (k := k) (x := j.getD k 0 - a.shape.getD k 0) (n := b.shape.getD k 0) (by lia)
  rwa [← ConcatCompat.pair_shape h] at this

theorem getElem_getElem_congr {as : List (NDArray α)} {c c' : Nat} (hc : c < as.length) (e : c = c')
    {x x' : List Nat} (ex : x = x') (hx : InBounds x (as[c]).shape) :
    (as[c])[x] = (as[c']'(e ▸ hc))[x']'(by subst e ex; exact hx) := by
  subst e ex; rfl

/-- An entry of the concatenation of two arrays along `k`: the entry of the first array if its
coordinate `k` is below the length of that array along `k`, otherwise the entry of the second array
with that length subtracted from the coordinate `k`. -/
theorem getElem_concat_pair (a b : NDArray α) (k : Nat) (h : ConcatCompat (shapes [a, b]) k)
    (j : List Nat) (hj : InBounds j (concat [a, b] k h).shape) :
    (concat [a, b] k h)[j] =
      if hlt : j.getD k 0 < a.shape.getD k 0 then a[j]'(inBounds_concat_pair_left hj hlt)
      else b[j.set k (j.getD k 0 - a.shape.getD k 0)]'(inBounds_concat_pair_right hj hlt) := by
  have hk : k < a.shape.length := h.1
  have hj' := hj
  rw [shape_concat_pair] at hj'
  have hlt' := getD_lt_of_inBounds (by simpa using hk) hj'
  rw [getD_set_self (by simpa using hk)] at hlt'
  rw [getElem_concat]
  split
  · rename_i hlt
    have hloc : locate (concatLengths (shapes [a, b]) k) (j.getD k 0) = (0, j.getD k 0) := by
      simp only [concatLengths, shapes, List.map_cons, List.map_nil, locate, hlt, ↓reduceIte]
    refine (getElem_getElem_congr _ (congrArg Prod.fst hloc)
      (congrArg (fun x : Nat × Nat => j.set k x.2) hloc) _).trans ?_
    exact getElem_congr (set_getD_self j k) _
  · rename_i hlt
    have hloc : locate (concatLengths (shapes [a, b]) k) (j.getD k 0) =
        (1, j.getD k 0 - a.shape.getD k 0) := by
      simp only [concatLengths, shapes, List.map_cons, List.map_nil, locate, hlt, ↓reduceIte,
        show j.getD k 0 - a.shape.getD k 0 < b.shape.getD k 0 by lia]
    exact getElem_getElem_congr _ (congrArg Prod.fst hloc)
      (congrArg (fun x : Nat × Nat => j.set k x.2) hloc) _

/-! ### Assembling `insert` -/

theorem normalizeAxis_natCast {n k : Nat} (hk : k < n) : normalizeAxis n (k : Int) = some k := by
  simp [normalizeAxis, hk]

theorem takeShape_singleton {s : Shape} {k : Nat} (hk : k < s.length) (m : Nat) :
    takeShape s [m] k = s.set k m := by
  rw [takeShape, List.set_eq_take_append_cons_drop]
  simp [hk]

theorem concatCompat_insert {arr V : NDArray α} {k L : Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k L) : ConcatCompat (shapes [arr, V]) k :=
  ⟨hk, fun t ht => by
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht
    rw [ht, hV, List.set_set]⟩

theorem getD_set_insert {s : Shape} {k : Nat} (hk : k < s.length) (L : Nat) :
    (s.set k L).getD k 0 = L :=
  getD_set_self hk L

theorem insertAssemble_valid {arr V : NDArray α} {k : Nat} {pos : List Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k pos.length) :
    IndicesIn (keepIndices (insertTable (arr.shape.getD k 0) pos))
      ((concat [arr, V] k (concatCompat_insert hk hV)).shape.getD k 0) := by
  apply keepIndices_valid
  intro p hp
  rw [shape_concat_pair, getD_set_self (show k < arr.shape.length from hk), hV, getD_set_self (show k < arr.shape.length from hk)]
  rw [insertTable_eq, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact insertSource_lt (List.mem_range.1 hq)

theorem insertAssemble_eq_take {arr V : NDArray α} {k : Nat} {pos : List Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k pos.length) :
    insertAssemble arr V k pos = some ((concat [arr, V] k (concatCompat_insert hk hV)).take
      (keepIndices (insertTable (arr.shape.getD k 0) pos)) k
      (by show k < (concat [arr, V] k _).shape.length; rw [shape_concat_pair, List.length_set]; exact hk)
      (insertAssemble_valid hk hV)) :=
  insertAssemble_eq arr V _ k pos (concat?_some_eq
    (show normalizeAxis (([arr, V] : List (NDArray α)).headD default).ndim (k : Int) = some k from
      normalizeAxis_natCast hk)
    (concatCompat_insert hk hV)) _ _

/-- The shape of `insertAssemble`: the shape of `arr`, with one more position along `k` per inserted
value. -/
theorem shape_of_insertAssemble {arr V r : NDArray α} {k : Nat} {pos : List Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k pos.length) (h : insertAssemble arr V k pos = some r) :
    r.shape = arr.shape.set k (arr.shape.getD k 0 + pos.length) := by
  rw [insertAssemble_eq_take hk hV, Option.some.injEq] at h
  subst h
  rw [shape_take, shape_keepIndices, length_insertTable, shape_concat_pair, hV,
    getD_set_self (show k < arr.shape.length from hk),
    takeShape_singleton (by rw [List.length_set]; exact hk), List.set_set]

theorem inBounds_of_insertAssemble {arr V r : NDArray α} {k : Nat} {pos : List Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k pos.length) (h : insertAssemble arr V k pos = some r)
    {j : List Nat} (hj : InBounds j r.shape) {x : Nat} (hx : x < arr.shape.getD k 0) :
    InBounds (j.set k x) arr.shape := by
  rw [shape_of_insertAssemble hk hV h] at hj
  have := hj.set_set (k := k) hx
  rwa [set_getD_self] at this

theorem inBounds_values_of_insertAssemble {arr V r : NDArray α} {k : Nat} {pos : List Nat}
    (hk : k < arr.ndim) (hV : V.shape = arr.shape.set k pos.length)
    (h : insertAssemble arr V k pos = some r) {j : List Nat} (hj : InBounds j r.shape) {x : Nat}
    (hx : x < pos.length) : InBounds (j.set k x) V.shape := by
  rw [shape_of_insertAssemble hk hV h] at hj
  rw [hV]
  exact hj.set_set hx

theorem getD_lt_of_insertAssemble {arr V r : NDArray α} {k : Nat} {pos : List Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k pos.length) (h : insertAssemble arr V k pos = some r)
    {j : List Nat} (hj : InBounds j r.shape) : j.getD k 0 < arr.shape.getD k 0 + pos.length := by
  rw [shape_of_insertAssemble hk hV h] at hj
  have := getD_lt_of_inBounds (by rw [List.length_set]; exact hk) hj
  rwa [getD_set_self (show k < arr.shape.length from hk)] at this

/-- The entry of `insertAssemble` at `j`: with `x` the source `insertSource` of the coordinate `k`
of `j`, the entry of `arr` at `x` if `x` is below the length `N` of `arr` along `k`, otherwise the
entry of the values at `x - N`. -/
theorem getElem_of_insertAssemble {arr V r : NDArray α} {k : Nat} {pos : List Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k pos.length) (h : insertAssemble arr V k pos = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = if hlt : insertSource (arr.shape.getD k 0) pos (j.getD k 0) < arr.shape.getD k 0 then
        arr[j.set k (insertSource (arr.shape.getD k 0) pos (j.getD k 0))]'(
          inBounds_of_insertAssemble hk hV h hj hlt)
      else V[j.set k (insertSource (arr.shape.getD k 0) pos (j.getD k 0) - arr.shape.getD k 0)]'(
          inBounds_values_of_insertAssemble hk hV h hj (by
            have := insertSource_lt (getD_lt_of_insertAssemble hk hV h hj); lia)) := by
  have hjr := getD_lt_of_insertAssemble hk hV h hj
  have hjs := hj
  rw [shape_of_insertAssemble hk hV h] at hjs
  have hjl : k < j.length := by rw [hjs.length_eq, List.length_set]; exact hk
  rw [insertAssemble_eq_take hk hV, Option.some.injEq] at h
  subst h
  rw [getElem_take]
  have hn : (keepIndices (insertTable (arr.shape.getD k 0) pos)).ndim = 1 := rfl
  have hd : (j.drop k).take 1 = [j.getD k 0] := by
    rw [List.drop_eq_getElem_cons hjl, getD_eq_getElem' hjl]; rfl
  have hind : (keepIndices (insertTable (arr.shape.getD k 0) pos))[[j.getD k 0]]'(by
      simpa [InBounds] using hjr) =
      ((insertSource (arr.shape.getD k 0) pos (j.getD k 0) : Nat) : Int) := by
    rw [getElem_keepIndices]
    simp [insertTable_eq]
  have hidx : j.take k ++ wrapIndex ((concat [arr, V] k (concatCompat_insert hk hV)).shape.getD k 0)
      ((keepIndices (insertTable (arr.shape.getD k 0) pos))[(j.drop k).take
        (keepIndices (insertTable (arr.shape.getD k 0) pos)).ndim]'(by
          rw [hn, hd]; simpa [InBounds] using hjr)) ::
      j.drop (k + (keepIndices (insertTable (arr.shape.getD k 0) pos)).ndim) =
      j.set k (insertSource (arr.shape.getD k 0) pos (j.getD k 0)) := by
    have e : (keepIndices (insertTable (arr.shape.getD k 0) pos))[(j.drop k).take
        (keepIndices (insertTable (arr.shape.getD k 0) pos)).ndim]'(by
          rw [hn, hd]; simpa [InBounds] using hjr) =
        ((insertSource (arr.shape.getD k 0) pos (j.getD k 0) : Nat) : Int) := by
      rw [← hind]
      exact getElem_congr (by rw [hn, hd]) _
    rw [e, hn, List.set_eq_take_append_cons_drop]
    simp only [wrapIndex, hjl, ↓reduceIte, Int.natCast_nonneg, Int.not_lt.2, Int.toNat_natCast]
  refine (getElem_congr hidx _).trans ?_
  rw [getElem_concat_pair]
  simp only [getD_set_self hjl, List.set_set]

/-! ### The values of `insert` -/

/-- The entry of a value of shape `s` that NumPy's assignment writes at the multi-index `b` of its
target: `b` padded on the left with zeros to the number of axes of `s` (the extra leading axes of the
value have length `1`), then broadcast to `s` (`broadcastIndex`). -/
@[expose] def assignSource (s : Shape) (b : List Nat) : List Nat :=
  broadcastIndex s (List.replicate (s.length - b.length) 0 ++ b)

/-- The coordinate `k` of `c` moved to the front: the inverse of NumPy's `moveaxis(·, 0, k)` on
multi-indices. -/
@[expose] def moveFront (k : Nat) (c : List Nat) : List Nat := c.getD k 0 :: c.eraseIdx k

theorem stripOnes_eq_replicate_append : (s : Shape) → (n : Nat) →
    s = List.replicate (s.length - (stripOnes s n).length) 1 ++ stripOnes s n
  | [], _ => rfl
  | d :: t, n => by
    unfold stripOnes
    split
    · rename_i hd
      have ih := stripOnes_eq_replicate_append t n
      have hle : (stripOnes t n).length ≤ t.length := by
        have := congrArg List.length ih
        simp only [List.length_append, List.length_replicate] at this
        lia
      rw [hd.1, List.length_cons, show t.length + 1 - (stripOnes t n).length =
        (t.length - (stripOnes t n).length) + 1 by lia, List.replicate_succ, List.cons_append,
        ← ih]
    · simp

theorem stripOnes_of_length_le {s : Shape} {n : Nat} (h : s.length ≤ n) : stripOnes s n = s := by
  cases s with
  | nil => rfl
  | cons d t =>
    unfold stripOnes
    simp only [List.length_cons] at h
    have : ¬ (d = 1 ∧ n < t.length + 1) := fun h' => by lia
    simp only [this, ↓reduceIte]

theorem broadcastIndexAux_nil (j : List Nat) : broadcastIndexAux [] j = [] := by
  cases j <;> rfl

theorem broadcastIndexAux_replicate_append : (m : Nat) → (s : Shape) → (x : List Nat) →
    m ≤ x.length →
    broadcastIndexAux (List.replicate m 1 ++ s) x = List.replicate m 0 ++ broadcastIndexAux s (x.drop m)
  | 0, _, _, _ => rfl
  | m + 1, s, i :: x, h => by
    simp only [List.replicate_succ, List.cons_append, broadcastIndexAux, ↓reduceIte, List.drop_succ_cons,
      List.cons.injEq, true_and]
    exact broadcastIndexAux_replicate_append m s x (by simp at h; lia)
  | m + 1, s, [], h => by simp at h

theorem assignSource_of_length_le {s : Shape} {b : List Nat} (h : s.length ≤ b.length) :
    assignSource s b = broadcastIndex s b := by
  simp [assignSource, show s.length - b.length = 0 by lia]

/-- With the extra leading axes of length `1` removed (`stripOnes`), the entry of the value is the
broadcast entry of the stripped value, after zeros for the removed axes. -/
theorem replicate_append_broadcastIndex_stripOnes (b : List Nat) : (s : Shape) →
    (stripOnes s b.length).length ≤ b.length →
    List.replicate (s.length - (stripOnes s b.length).length) 0 ++
      broadcastIndex (stripOnes s b.length) b = assignSource s b
  | [], _ => by simp [stripOnes, assignSource, broadcastIndex, broadcastIndexAux_nil]
  | d :: t, h => by
    unfold stripOnes at h ⊢
    split
    · rename_i hd
      simp only [hd, and_self, ↓reduceIte] at h
      have ih := replicate_append_broadcastIndex_stripOnes b t h
      have hle : (stripOnes t b.length).length ≤ t.length := by
        have := congrArg List.length (stripOnes_eq_replicate_append t b.length)
        simp only [List.length_append, List.length_replicate] at this
        lia
      rw [List.length_cons, show t.length + 1 - (stripOnes t b.length).length =
        (t.length - (stripOnes t b.length).length) + 1 by lia, List.replicate_succ, List.cons_append,
        ih, hd.1]
      unfold assignSource broadcastIndex
      simp only [List.length_cons, List.length_append, List.length_replicate,
        show t.length + 1 - b.length = (t.length - b.length) + 1 by lia, List.replicate_succ,
        List.cons_append, show t.length - b.length + b.length - t.length = 0 by lia, List.drop_zero]
      rw [show t.length - b.length + b.length + 1 - (t.length + 1) = 0 by lia, List.drop_zero]
      simp [broadcastIndexAux]
    · rename_i hd
      simp only [hd, ↓reduceIte] at h
      simp only [Nat.sub_self, List.replicate_zero, List.nil_append]
      exact (assignSource_of_length_le h).symm

theorem broadcastsTo_length_le {s r : Shape} (h : BroadcastsTo s r) : s.length ≤ r.length := h.1

/-- The entry of the value given by `assignSource` is valid. -/
theorem inBounds_assignSource {s r : Shape} {b : List Nat} (hv : BroadcastsTo (stripOnes s r.length) r)
    (hb : InBounds b r) : InBounds (assignSource s b) s := by
  rw [← hb.length_eq] at hv
  rw [← replicate_append_broadcastIndex_stripOnes b s (hb.length_eq ▸ hv.1)]
  conv => rhs; rw [stripOnes_eq_replicate_append s b.length]
  exact inBounds_append (inBounds_replicate_zero _ Nat.one_pos)
    (inBounds_broadcastIndex hv hb)

theorem flatIndex_replicate_append : (m : Nat) → (s : Shape) → (i : List Nat) →
    Shape.flatIndex (List.replicate m 1 ++ s) (List.replicate m 0 ++ i) = Shape.flatIndex s i
  | 0, _, _ => rfl
  | m + 1, s, i => by
    simp only [List.replicate_succ, List.cons_append, Shape.flatIndex_cons_cons, Nat.zero_mul,
      Nat.zero_add]
    exact flatIndex_replicate_append m s i

/-- An entry of a reshaped array is the entry of the array with the same row-major position. -/
theorem getElem_reshape_of_flatIndex_eq (v : NDArray α) (t : Shape) (h : t.size = v.shape.size)
    {x y : List Nat} (hx : InBounds x (v.reshape t h).shape) (hy : InBounds y v.shape)
    (e : Shape.flatIndex t x = Shape.flatIndex v.shape y) : (v.reshape t h)[x] = v[y] := by
  rw [getElem_reshape]
  apply getElem_congr
  rw [e, unflattenIndex_flatIndex hy]

theorem insertValues_eq {v : NDArray α} {block : Shape}
    (hv : BroadcastsTo (stripOnes v.shape block.length) block) :
    insertValues v block = some ((v.reshape (stripOnes v.shape block.length)
      (size_stripOnes _ _)).broadcastTo block (by rwa [shape_reshape])) := by
  unfold insertValues broadcastTo?
  simp only [shape_reshape, hv, ↓reduceDIte]

theorem isSome_insertValues_iff {v : NDArray α} {block : Shape} :
    (insertValues v block).isSome ↔ BroadcastsTo (stripOnes v.shape block.length) block := by
  by_cases hv : BroadcastsTo (stripOnes v.shape block.length) block
  · simp [insertValues_eq hv, hv]
  · unfold insertValues broadcastTo?
    simp only [shape_reshape, hv, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true]

/-- The values of `insert` have the shape of their block. -/
theorem shape_of_insertValues {v V : NDArray α} {block : Shape} (h : insertValues v block = some V) :
    V.shape = block := by
  have hv := isSome_insertValues_iff.1 (by rw [h]; rfl)
  rw [insertValues_eq hv, Option.some.injEq] at h
  rw [← h, shape_broadcastTo]

theorem broadcastsTo_of_insertValues {v V : NDArray α} {block : Shape}
    (h : insertValues v block = some V) : BroadcastsTo (stripOnes v.shape block.length) block :=
  isSome_insertValues_iff.1 (by rw [h]; rfl)

/-- The entry of the values of `insert` at `b` is the entry of `v` at `assignSource v.shape b`: NumPy
broadcasts the values to their block, after removing their extra leading axes of length `1`. -/
theorem getElem_of_insertValues {v V : NDArray α} {block : Shape} (h : insertValues v block = some V)
    (b : List Nat) (hb : InBounds b V.shape) :
    V[b] = v[assignSource v.shape b]'(inBounds_assignSource (broadcastsTo_of_insertValues h)
      (shape_of_insertValues h ▸ hb)) := by
  have hv := broadcastsTo_of_insertValues h
  have hb' : InBounds b block := shape_of_insertValues h ▸ hb
  rw [insertValues_eq hv, Option.some.injEq] at h
  subst h
  rw [getElem_broadcastTo]
  have hlen := hb'.length_eq
  rw [← hlen] at hv
  apply getElem_reshape_of_flatIndex_eq
  simp only [shape_reshape]
  rw [← hlen, ← replicate_append_broadcastIndex_stripOnes b v.shape (by have := hv.1; lia)]
  have hs := stripOnes_eq_replicate_append v.shape b.length
  generalize stripOnes v.shape b.length = s' at hs ⊢
  generalize v.shape.length - s'.length = m at hs ⊢
  rw [hs, flatIndex_replicate_append]

/-! ### Moving the first axis -/

theorem ndim_reshape_eq (v : NDArray α) (t : Shape) (h : t.size = v.shape.size) :
    (v.reshape t h).ndim = t.length := by
  rw [ndim, shape_reshape]


theorem moveaxisPerm_zero (D k : Nat) :
    moveaxisPerm D 0 k = (List.range' 1 (D - 1)).insertIdx k 0 := by
  simp [moveaxisPerm, List.erase_range]

theorem length_moveaxisPerm_zero {D k : Nat} (hk : k < D) : (moveaxisPerm D 0 k).length = D := by
  rw [moveaxisPerm_zero, List.length_insertIdx_of_le_length (by simp; lia)]
  simp; lia

theorem getElem_moveaxisPerm_zero {D k i : Nat} (hi : i < (moveaxisPerm D 0 k).length) :
    (moveaxisPerm D 0 k)[i] = if i < k then i + 1 else if i = k then 0 else i := by
  simp only [moveaxisPerm_zero]
  rw [List.getElem_insertIdx]
  split
  · simp; lia
  · split
    · rfl
    · simp; lia

theorem isPermutation_moveaxisPerm_zero {D k : Nat} (hk : k < D) :
    IsPermutation (moveaxisPerm D 0 k) D := by
  unfold IsPermutation moveaxisPerm
  refine (List.perm_insertIdx 0 _ ?_).trans (List.perm_cons_erase (List.mem_range.2 (by lia))).symm
  rw [List.erase_range]
  simp; lia

theorem idxOf_moveaxisPerm_zero {D k m : Nat} (hk : k < D) (hm : m < D) :
    (moveaxisPerm D 0 k).idxOf m = if m = 0 then k else if m ≤ k then m - 1 else m := by
  have hnd : (moveaxisPerm D 0 k).Nodup :=
    (isPermutation_moveaxisPerm_zero hk).nodup_iff.2 List.nodup_range
  have hlen := length_moveaxisPerm_zero hk
  have key : ∀ i (hi : i < (moveaxisPerm D 0 k).length), (moveaxisPerm D 0 k)[i] = m →
      (moveaxisPerm D 0 k).idxOf m = i := by
    intro i hi he
    rw [← he]
    exact hnd.idxOf_getElem i hi
  split
  · rename_i h0
    exact key k (by lia) (by rw [getElem_moveaxisPerm_zero]; simp [h0])
  · split
    · exact key (m - 1) (by lia) (by rw [getElem_moveaxisPerm_zero]; split <;> lia)
    · exact key m (by lia) (by
        rw [getElem_moveaxisPerm_zero]
        simp only [show ¬ m < k by lia, show m ≠ k by lia, ↓reduceIte])

/-- Moving the first axis to `k` takes the coordinate `k` of a multi-index back to the front. -/
theorem permuteSource_moveaxisPerm_zero {D k : Nat} (hk : k < D) {c : List Nat} (hc : c.length = D) :
    permuteSource (moveaxisPerm D 0 k) D c = moveFront k c := by
  apply List.ext_getElem
  · simp [permuteSource, moveFront, List.length_eraseIdx, hc]; lia
  · intro i h1 h2
    have hi : i < D := by simpa [permuteSource] using h1
    simp only [permuteSource, List.getElem_map, List.getElem_range]
    rw [idxOf_moveaxisPerm_zero hk hi]
    cases i with
    | zero => simp [moveFront]
    | succ i =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, moveFront, List.getElem_cons_succ,
        List.getElem_eraseIdx]
      split
      · split
        · rw [getD_eq_getElem' (by lia)]; congr 1
        · lia
      · split
        · lia
        · rw [getD_eq_getElem' (by lia)]

theorem moveFront_permuteShape_moveaxisPerm_zero {D k : Nat} (hk : k < D) {s : Shape}
    (hs : s.length = D) : moveFront k (permuteShape s (moveaxisPerm D 0 k)) = s := by
  have hlen := length_moveaxisPerm_zero hk
  apply List.ext_getElem
  · simp [moveFront, permuteShape, List.length_eraseIdx, hlen, hs]; lia
  · intro i h1 h2
    cases i with
    | zero =>
      simp only [moveFront, List.getElem_cons_zero, permuteShape]
      rw [getD_eq_getElem' (by simp; lia), List.getElem_map, getElem_moveaxisPerm_zero]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [getD_eq_getElem' (by lia)]
    | succ i =>
      simp only [moveFront, List.getElem_cons_succ, List.getElem_eraseIdx, permuteShape,
        List.getElem_map]
      split
      · rename_i hik
        rw [getElem_moveaxisPerm_zero]
        simp only [hik, ↓reduceIte]
        rw [getD_eq_getElem' (by lia)]
      · rw [getElem_moveaxisPerm_zero]
        simp only [show ¬ i + 1 < k by lia, show i + 1 ≠ k by lia, ↓reduceIte]
        rw [getD_eq_getElem' (by lia)]

theorem length_broadcastIndexAux : (s : Shape) → (x : List Nat) →
    (broadcastIndexAux s x).length = Nat.min s.length x.length
  | [], x => by simp only [broadcastIndexAux_nil, List.length_nil]; lia
  | _ :: _, [] => by simp only [broadcastIndexAux, List.length_nil]; lia
  | d :: s, i :: x => by
    simp only [broadcastIndexAux, List.length_cons, length_broadcastIndexAux s x]
    lia

theorem getElem_broadcastIndexAux : (s : Shape) → (x : List Nat) → (i : Nat) →
    (h : i < (broadcastIndexAux s x).length) →
    (broadcastIndexAux s x)[i] = if s[i]'(by rw [length_broadcastIndexAux] at h; lia) = 1 then 0
      else x[i]'(by rw [length_broadcastIndexAux] at h; lia)
  | [], x, i, h => by simp [broadcastIndexAux_nil] at h
  | _ :: _, [], i, h => by simp [broadcastIndexAux] at h
  | d :: s, j :: x, 0, h => rfl
  | d :: s, j :: x, i + 1, h =>
    getElem_broadcastIndexAux s x i (by simp only [broadcastIndexAux, List.length_cons] at h; lia)

/-- Broadcasting commutes with moving a coordinate to the front. -/
theorem broadcastIndexAux_moveFront {t x : List Nat} {k : Nat} (hk : k < t.length)
    (hx : x.length = t.length) :
    broadcastIndexAux (moveFront k t) (moveFront k x) = moveFront k (broadcastIndexAux t x) := by
  have hl : (broadcastIndexAux t x).length = t.length := by rw [length_broadcastIndexAux]; lia
  apply List.ext_getElem
  · simp [moveFront, length_broadcastIndexAux, List.length_eraseIdx, hx, hl]
  · intro i h1 h2
    cases i with
    | zero =>
      simp only [moveFront, broadcastIndexAux, List.getElem_cons_zero]
      rw [getD_eq_getElem' (by lia), getD_eq_getElem' (by lia), getD_eq_getElem' (by lia),
        getElem_broadcastIndexAux]
    | succ i =>
      simp only [moveFront, broadcastIndexAux, List.getElem_cons_succ]
      rw [getElem_broadcastIndexAux, List.getElem_eraseIdx, List.getElem_eraseIdx,
        List.getElem_eraseIdx]
      split
      · rw [getElem_broadcastIndexAux]
      · rw [getElem_broadcastIndexAux]

theorem moveaxis?_zero_eq (v : NDArray α) {k : Nat} (hk : k < v.ndim) :
    v.moveaxis? 0 k =
      some (v.permuteDims (moveaxisPerm v.ndim 0 k) (isPermutation_moveaxisPerm_zero hk)) := by
  unfold moveaxis? permuteDims?
  simp only [isPermutation_moveaxisPerm_zero hk, ↓reduceDIte]

theorem padLeft_eq (s : Shape) (n : Nat) : padLeft s n = List.replicate (n - s.length) 1 ++ s := rfl

/-- The array reshaped with leading axes of length `1` (NumPy's `ndmin`) has the entries of the
array. -/
theorem getElem_reshape_padLeft (v : NDArray α) (n : Nat) (h : (padLeft v.shape n).size = v.shape.size)
    (i : List Nat) (hi : InBounds i v.shape) :
    (v.reshape (padLeft v.shape n) h)[List.replicate (n - v.ndim) 0 ++ i]'(by
      rw [shape_reshape, padLeft_eq]
      exact inBounds_append (inBounds_replicate_zero _ Nat.one_pos) hi) = v[i] := by
  apply getElem_reshape_of_flatIndex_eq
  rw [padLeft_eq]
  exact flatIndex_replicate_append _ _ _

/-! ### The entries of the values of `insert` -/

theorem broadcastIndex_of_length_eq {s : Shape} {y : List Nat} (h : y.length = s.length) :
    broadcastIndex s y = broadcastIndexAux s y := by
  simp [broadcastIndex, h]

@[simp] theorem length_assignSource (s : Shape) (b : List Nat) : (assignSource s b).length = s.length := by
  unfold assignSource broadcastIndex
  rw [length_broadcastIndexAux]
  simp only [List.length_drop, List.length_append, List.length_replicate]
  lia

/-- The values padded with leading axes of length `1` to the number of axes of the target: the same
entries, after zeros for the added axes. -/
theorem assignSource_padLeft (s : Shape) (b : List Nat) :
    assignSource (padLeft s b.length) b =
      List.replicate (b.length - s.length) 0 ++ assignSource s b := by
  unfold assignSource
  have hx : (List.replicate (s.length - b.length) 0 ++ b).length = (padLeft s b.length).length := by
    simp; lia
  rw [show (padLeft s b.length).length - b.length = s.length - b.length by simp; lia,
    broadcastIndex_of_length_eq hx, padLeft_eq,
    broadcastIndexAux_replicate_append _ _ _ (by simp; lia)]
  congr 1
  unfold broadcastIndex
  congr 2
  simp; lia

/-- The values with their first axis moved to `k` (NumPy's `insert` at a scalar position): the
coordinate `k` moves back to the front. -/
theorem moveFront_assignSource_moveaxis (s : Shape) {b : List Nat} {k : Nat} (hk : k < b.length) :
    moveFront k (assignSource (permuteShape (padLeft s b.length)
        (moveaxisPerm (padLeft s b.length).length 0 k)) b) =
      List.replicate (b.length - s.length) 0 ++
        broadcastIndex s (moveFront k (List.replicate (s.length - b.length) 0 ++ b)) := by
  have hk' : k < (padLeft s b.length).length := by simp; lia
  have hs2 : (permuteShape (padLeft s b.length) (moveaxisPerm (padLeft s b.length).length 0 k)).length =
      (padLeft s b.length).length := by
    simp only [permuteShape, List.length_map, length_moveaxisPerm_zero hk']
  have hx : (List.replicate (s.length - b.length) 0 ++ b).length = (padLeft s b.length).length := by
    simp; lia
  unfold assignSource
  rw [hs2, show (padLeft s b.length).length - b.length = s.length - b.length by simp; lia,
    broadcastIndex_of_length_eq (by rw [hs2, hx]),
    ← broadcastIndexAux_moveFront (by rw [hs2]; exact hk') (by rw [hs2, hx]),
    moveFront_permuteShape_moveaxisPerm_zero hk' rfl, padLeft_eq,
    broadcastIndexAux_replicate_append _ _ _ (by simp [moveFront, List.length_eraseIdx]; lia)]
  congr 1
  unfold broadcastIndex
  congr 2
  simp [moveFront, List.length_eraseIdx]
  lia

/-- The entries of the values of `insert` for a list of one position: the values padded to `n` axes
and broadcast to their block. -/
theorem getElem_insertValues_padLeft {v V : NDArray α} {n : Nat} {block : Shape}
    (hb : block.length = n)
    (h : insertValues (v.reshape (padLeft v.shape n) (size_padLeft _ _)) block = some V)
    (b : List Nat) (hbV : InBounds b V.shape) :
    V[b] = v[assignSource v.shape b]'(by
      have hb' : InBounds b block := shape_of_insertValues h ▸ hbV
      have := inBounds_assignSource (broadcastsTo_of_insertValues h) hb'
      rw [shape_reshape, ← hb'.length_eq.trans hb, assignSource_padLeft, padLeft_eq] at this
      exact this.append_right (by simp)) := by
  have hb' : InBounds b block := shape_of_insertValues h ▸ hbV
  have hbn : b.length = n := hb'.length_eq.trans hb
  rw [getElem_of_insertValues h]
  have e : assignSource (v.reshape (padLeft v.shape n) (size_padLeft _ _)).shape b =
      List.replicate (n - v.ndim) 0 ++ assignSource v.shape b := by
    rw [shape_reshape, ← hbn, assignSource_padLeft]; rfl
  rw [getElem_congr e]
  exact getElem_reshape_padLeft v n _ _ _

/-- The multi-index of the padded values with their first axis moved to `k`, from which the
values of `insert` at a scalar position take their entry at `b`. -/
theorem permuteSource_assignSource_insert {s : Shape} {n k : Nat} (hk : k < n) {b : List Nat}
    (hb : b.length = n) :
    permuteSource (moveaxisPerm (padLeft s n).length 0 k) (padLeft s n).length
        (assignSource (permuteShape (padLeft s n) (moveaxisPerm (padLeft s n).length 0 k)) b) =
      List.replicate (n - s.length) 0 ++
        broadcastIndex s (moveFront k (List.replicate (s.length - n) 0 ++ b)) := by
  subst hb
  rw [permuteSource_moveaxisPerm_zero (by simp; lia) (by
    rw [length_assignSource]
    simp only [permuteShape, List.length_map]
    exact length_moveaxisPerm_zero (by simp; lia)), moveFront_assignSource_moveaxis _ hk]

theorem inBounds_insertScalar {s : Shape} {n k : Nat} (hk : k < n) {block : Shape}
    (hb : block.length = n)
    (hv : BroadcastsTo (stripOnes (permuteShape (padLeft s n) (moveaxisPerm (padLeft s n).length 0 k))
      block.length) block) {b : List Nat} (hbb : InBounds b block) :
    InBounds (broadcastIndex s (moveFront k (List.replicate (s.length - n) 0 ++ b))) s := by
  have h1 := inBounds_permuteSource (s := padLeft s n)
    (isPermutation_moveaxisPerm_zero (show k < (padLeft s n).length by simp; lia))
    (inBounds_assignSource hv hbb)
  rw [permuteSource_assignSource_insert hk (hbb.length_eq.trans hb), padLeft_eq] at h1
  exact h1.append_right (by simp)

/-- The entries of the values of `insert` for a scalar position: the values padded to `n` axes, with
their first axis moved to `k`, broadcast to their block. -/
theorem getElem_insertValues_moveaxis {v V : NDArray α} {n k : Nat} (hk : k < n) {block : Shape}
    (hb : block.length = n)
    (hp : IsPermutation (moveaxisPerm (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim 0 k)
      (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim)
    (h : insertValues ((v.reshape (padLeft v.shape n) (size_padLeft _ _)).permuteDims
      (moveaxisPerm (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim 0 k) hp) block = some V)
    (b : List Nat) (hbV : InBounds b V.shape) :
    V[b] = v[broadcastIndex v.shape (moveFront k (List.replicate (v.ndim - n) 0 ++ b))]'(
      inBounds_insertScalar hk hb (by
        have := broadcastsTo_of_insertValues h
        simpa only [shape_permuteDims, shape_reshape, ndim_reshape_eq, hb] using this)
        (shape_of_insertValues h ▸ hbV)) := by
  have hb' : InBounds b block := shape_of_insertValues h ▸ hbV
  have hbn : b.length = n := hb'.length_eq.trans hb
  rw [getElem_of_insertValues h, getElem_permuteDims]
  have e : permuteSource (moveaxisPerm (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim 0 k)
      (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim
      (assignSource ((v.reshape (padLeft v.shape n) (size_padLeft _ _)).permuteDims
        (moveaxisPerm (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim 0 k) hp).shape b) =
      List.replicate (n - v.ndim) 0 ++
        broadcastIndex v.shape (moveFront k (List.replicate (v.ndim - n) 0 ++ b)) := by
    simp only [shape_permuteDims, shape_reshape, ndim]
    exact permuteSource_assignSource_insert hk hbn
  refine (getElem_congr e _).trans ?_
  exact getElem_reshape_padLeft v n _ _ _

/-! ### `insert` at consecutive positions -/

/-- The shape of `insertAssemble` at consecutive positions. -/
theorem shape_of_insertAssemble_range {arr V r : NDArray α} {k idx m : Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k m)
    (h : insertAssemble arr V k ((List.range m).map (idx + ·)) = some r) :
    r.shape = arr.shape.set k (arr.shape.getD k 0 + m) := by
  have := shape_of_insertAssemble hk (by simpa using hV) h
  simpa using this

/-- The entries of `insertAssemble` at the consecutive positions `idx, …, idx + m - 1`: the entries
of `arr` before them, the values among them, the remaining entries of `arr` after them. -/
theorem getElem_of_insertAssemble_range {arr V r : NDArray α} {k idx m : Nat} (hk : k < arr.ndim)
    (hidx : idx ≤ arr.shape.getD k 0) (hV : V.shape = arr.shape.set k m)
    (h : insertAssemble arr V k ((List.range m).map (idx + ·)) = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = if h1 : j.getD k 0 < idx then arr[j]'(by
        have := inBounds_of_insertAssemble hk (by simpa using hV) h hj (x := j.getD k 0) (by lia)
        rwa [set_getD_self] at this)
      else if h2 : j.getD k 0 < idx + m then V[j.set k (j.getD k 0 - idx)]'(
        inBounds_values_of_insertAssemble hk (by simpa using hV) h hj (by
          simp only [List.length_map, List.length_range]; lia))
      else arr[j.set k (j.getD k 0 - m)]'(inBounds_of_insertAssemble hk (by simpa using hV) h hj (by
        have := getD_lt_of_insertAssemble hk (by simpa using hV) h hj
        simp only [List.length_map, List.length_range] at this; lia)) := by
  rw [getElem_of_insertAssemble hk (by simpa using hV) h]
  have hs := insertSource_map_range_add (arr.shape.getD k 0) idx m (j.getD k 0)
  split
  · rename_i hlt
    split
    · rename_i h1
      simp only [h1, ↓reduceIte] at hs
      exact getElem_congr (by rw [hs, set_getD_self]) _
    · rename_i h1
      split
      · rename_i h2
        simp only [h1, h2, ↓reduceIte] at hs
        lia
      · rename_i h2
        simp only [h1, h2, ↓reduceIte] at hs
        exact getElem_congr (by rw [hs]) _
  · rename_i hlt
    split
    · rename_i h1
      simp only [h1, ↓reduceIte] at hs
      lia
    · rename_i h1
      split
      · rename_i h2
        simp only [h1, h2, ↓reduceIte] at hs
        exact getElem_congr (by rw [hs]; congr 1; lia) _
      · rename_i h2
        simp only [h1, h2, ↓reduceIte] at hs
        have := getD_lt_of_insertAssemble hk (by simpa using hV) h hj
        simp only [List.length_map, List.length_range] at this
        lia

/-! ### `insert` -/

theorem lt_ndim_reshape_padLeft (v : NDArray α) {n k : Nat} (hk : k < n) :
    k < (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim := by
  rw [ndim, shape_reshape, length_padLeft]; lia

theorem getD_permuteShape_moveaxisPerm_zero {s : Shape} {k : Nat} (hk : k < s.length) :
    (permuteShape s (moveaxisPerm s.length 0 k)).getD k 0 = s.getD 0 0 := by
  have := congrArg (fun l => l.getD 0 0) (moveFront_permuteShape_moveaxisPerm_zero hk rfl)
  simpa [moveFront] using this

/-- The number of values that `insert` inserts at a scalar position: the length of the first axis of
the values, padded with leading axes of length `1` to the number of axes of `a`. -/
theorem getD_shape_moveaxis_insert (v : NDArray α) {n k : Nat} (hk : k < n)
    (hp : IsPermutation (moveaxisPerm (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim 0 k)
      (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim) :
    ((v.reshape (padLeft v.shape n) (size_padLeft _ _)).permuteDims
      (moveaxisPerm (v.reshape (padLeft v.shape n) (size_padLeft _ _)).ndim 0 k) hp).shape.getD k 0 =
      (padLeft v.shape n).getD 0 0 := by
  rw [shape_permuteDims]
  simp only [ndim, shape_reshape]
  exact getD_permuteShape_moveaxisPerm_zero (by simp; lia)

theorem insert?_some {a v : NDArray α} {obj : InsertIndex} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) :
    a.insert? obj v (some ax) = (do
      let N := a.shape.getD k 0
      let single : Option (Int × Bool) := match obj with
        | .scalar i => some (i, true)
        | .list [i] => some (i, false)
        | .list _ => none
      match single with
      | some (i, isScalar) =>
        if i < -(N : Int) ∨ i > N then none
        else
          let idx := (if i < 0 then i + N else i).toNat
          let v1 := v.reshape (padLeft v.shape a.ndim) (size_padLeft _ _)
          let v2 ← if isScalar then v1.moveaxis? 0 k else some v1
          let numnew := v2.shape.getD k 0
          let V ← insertValues v2 (a.shape.set k numnew)
          insertAssemble a V k ((List.range numnew).map (idx + ·))
      | none =>
        match obj with
        | .list is =>
          match insertPositions N is with
          | none => none
          | some pos =>
            if !pos.Nodup && N != 1 then none
            else
              let V ← insertValues v (a.shape.set k is.length)
              insertAssemble a V k pos
        | .scalar _ => none) := by
  unfold insert?
  rw [deleteTarget_some a hk]
  rfl

/-- `insert` at a scalar position, when it succeeds: the position is in `[-N, N]`, and the result
assembles `a` and the values, padded to the axes of `a` with their first axis moved to `k` and
broadcast to their block. -/
theorem insert?_scalar_eq_some {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.scalar i) v (some ax) = some r) :
    (-(a.shape.getD k 0 : Int) ≤ i ∧ i ≤ a.shape.getD k 0) ∧
      ∃ V, insertValues ((v.reshape (padLeft v.shape a.ndim) (size_padLeft _ _)).permuteDims
        (moveaxisPerm (v.reshape (padLeft v.shape a.ndim) (size_padLeft _ _)).ndim 0 k)
        (isPermutation_moveaxisPerm_zero (lt_ndim_reshape_padLeft v (normalizeAxis_lt hk))))
        (a.shape.set k ((padLeft v.shape a.ndim).getD 0 0)) = some V ∧
      insertAssemble a V k ((List.range ((padLeft v.shape a.ndim).getD 0 0)).map
        (wrapIndex (a.shape.getD k 0) i + ·)) = some r := by
  rw [insert?_some hk] at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · cases h
  · rename_i hi
    refine ⟨by lia, ?_⟩
    simp only [↓reduceIte, moveaxis?_zero_eq _ (lt_ndim_reshape_padLeft v (normalizeAxis_lt hk)),
      Option.bind_some, getD_shape_moveaxis_insert v (normalizeAxis_lt hk)] at h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨V, hV, h⟩

theorem wrapIndex_le {N : Nat} {i : Int} (h1 : -(N : Int) ≤ i) (h2 : i ≤ N) : wrapIndex N i ≤ N := by
  unfold wrapIndex; split <;> lia

/-- The shape of `insert` at a scalar position: the shape of `a`, with `m` more entries along the
axis, where `m` is the length of the first axis of the values padded to the axes of `a`. -/
theorem shape_insert?_scalar {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.scalar i) v (some ax) = some r) :
    r.shape = a.shape.set k (a.shape.getD k 0 + (padLeft v.shape a.ndim).getD 0 0) := by
  obtain ⟨-, V, hV, hA⟩ := insert?_scalar_eq_some hk h
  exact shape_of_insertAssemble_range (normalizeAxis_lt hk) (shape_of_insertValues hV) hA

theorem inBounds_insert?_scalar_values {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.scalar i) v (some ax) = some r)
    {j : List Nat} (hj : InBounds j r.shape) (h1 : ¬ j.getD k 0 < wrapIndex (a.shape.getD k 0) i)
    (h2 : j.getD k 0 < wrapIndex (a.shape.getD k 0) i + (padLeft v.shape a.ndim).getD 0 0) :
    InBounds (broadcastIndex v.shape (moveFront k (List.replicate (v.ndim - a.ndim) 0 ++
      j.set k (j.getD k 0 - wrapIndex (a.shape.getD k 0) i)))) v.shape := by
  obtain ⟨-, V, hV, -⟩ := insert?_scalar_eq_some hk h
  have hv := broadcastsTo_of_insertValues hV
  simp only [shape_permuteDims, shape_reshape, ndim_reshape_eq] at hv
  rw [shape_insert?_scalar hk h] at hj
  exact inBounds_insertScalar (normalizeAxis_lt hk) (by simp [ndim]) hv
    (hj.set_set (n := (padLeft v.shape a.ndim).getD 0 0) (by lia))

/-- The entries of `insert` at a scalar position `i` along the axis `k`, with `idx` the position `i`
counted from the start (`wrapIndex`) and `m` the number of inserted values: the entries of `a` before
`idx`; then the values, padded with leading axes of length `1` to the axes of `a`, with their first
axis moved to `k`, and broadcast to their block (`broadcastIndex`); then the remaining entries of `a`. -/
theorem getElem_insert?_scalar {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.scalar i) v (some ax) = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] =
      if h1 : j.getD k 0 < wrapIndex (a.shape.getD k 0) i then
        a[j]'(by
          obtain ⟨hi, -⟩ := insert?_scalar_eq_some hk h
          have := wrapIndex_le hi.1 hi.2
          rw [shape_insert?_scalar hk h] at hj
          exact hj.of_set (by lia))
      else if h2 : j.getD k 0 < wrapIndex (a.shape.getD k 0) i + (padLeft v.shape a.ndim).getD 0 0 then
        v[broadcastIndex v.shape (moveFront k (List.replicate (v.ndim - a.ndim) 0 ++
          j.set k (j.getD k 0 - wrapIndex (a.shape.getD k 0) i)))]'(
          inBounds_insert?_scalar_values hk h hj h1 h2)
      else
        a[j.set k (j.getD k 0 - (padLeft v.shape a.ndim).getD 0 0)]'(by
          rw [shape_insert?_scalar hk h] at hj
          have := getD_lt_of_inBounds_set (normalizeAxis_lt hk) hj
          exact hj.set_of_set (by lia)) := by
  obtain ⟨hi, V, hV, hA⟩ := insert?_scalar_eq_some hk h
  rw [getElem_of_insertAssemble_range (normalizeAxis_lt hk) (wrapIndex_le hi.1 hi.2)
    (shape_of_insertValues hV) hA]
  split
  · rfl
  · split
    · exact getElem_insertValues_moveaxis (normalizeAxis_lt hk) (by simp [ndim]) _ hV _ _
    · rfl

/-- `insert` at a list of one position, when it succeeds: the position is in `[-N, N]`, and the
result assembles `a` and the values, padded to the axes of `a` and broadcast to their block. -/
theorem insert?_single_eq_some {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.list [i]) v (some ax) = some r) :
    (-(a.shape.getD k 0 : Int) ≤ i ∧ i ≤ a.shape.getD k 0) ∧
      ∃ V, insertValues (v.reshape (padLeft v.shape a.ndim) (size_padLeft _ _))
        (a.shape.set k ((padLeft v.shape a.ndim).getD k 0)) = some V ∧
      insertAssemble a V k ((List.range ((padLeft v.shape a.ndim).getD k 0)).map
        (wrapIndex (a.shape.getD k 0) i + ·)) = some r := by
  rw [insert?_some hk] at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · cases h
  · rename_i hi
    refine ⟨by lia, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, shape_reshape] at h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨V, hV, h⟩

/-- The shape of `insert` at a list of one position: the shape of `a`, with `m` more entries along
the axis, where `m` is the length along the axis of the values padded to the axes of `a`. -/
theorem shape_insert?_single {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.list [i]) v (some ax) = some r) :
    r.shape = a.shape.set k (a.shape.getD k 0 + (padLeft v.shape a.ndim).getD k 0) := by
  obtain ⟨-, V, hV, hA⟩ := insert?_single_eq_some hk h
  exact shape_of_insertAssemble_range (normalizeAxis_lt hk) (shape_of_insertValues hV) hA

theorem inBounds_insert?_single_values {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.list [i]) v (some ax) = some r)
    {j : List Nat} (hj : InBounds j r.shape) (h1 : ¬ j.getD k 0 < wrapIndex (a.shape.getD k 0) i)
    (h2 : j.getD k 0 < wrapIndex (a.shape.getD k 0) i + (padLeft v.shape a.ndim).getD k 0) :
    InBounds (assignSource v.shape (j.set k (j.getD k 0 - wrapIndex (a.shape.getD k 0) i))) v.shape := by
  obtain ⟨-, V, hV, -⟩ := insert?_single_eq_some hk h
  have hb : InBounds (j.set k (j.getD k 0 - wrapIndex (a.shape.getD k 0) i)) V.shape := by
    rw [shape_insert?_single hk h] at hj
    rw [shape_of_insertValues hV]
    exact hj.set_set (by lia)
  have := inBounds_assignSource (broadcastsTo_of_insertValues hV) (shape_of_insertValues hV ▸ hb)
  have hbl : (j.set k (j.getD k 0 - wrapIndex (a.shape.getD k 0) i)).length = a.ndim := by
    rw [shape_of_insertValues hV] at hb
    rw [hb.length_eq, List.length_set]; rfl
  rw [shape_reshape, ← hbl, assignSource_padLeft, padLeft_eq] at this
  exact this.append_right (by simp)

/-- The entries of `insert` at a list of one position `[i]` along the axis `k`, with `idx` the
position `i` counted from the start (`wrapIndex`) and `m` the number of inserted values: the entries
of `a` before `idx`; then the values, broadcast to their block (`assignSource`); then the remaining
entries of `a`. -/
theorem getElem_insert?_single {a v r : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.insert? (.list [i]) v (some ax) = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] =
      if h1 : j.getD k 0 < wrapIndex (a.shape.getD k 0) i then
        a[j]'(by
          obtain ⟨hi, -⟩ := insert?_single_eq_some hk h
          have := wrapIndex_le hi.1 hi.2
          rw [shape_insert?_single hk h] at hj
          exact hj.of_set (by lia))
      else if h2 : j.getD k 0 < wrapIndex (a.shape.getD k 0) i + (padLeft v.shape a.ndim).getD k 0 then
        v[assignSource v.shape (j.set k (j.getD k 0 - wrapIndex (a.shape.getD k 0) i))]'(
          inBounds_insert?_single_values hk h hj h1 h2)
      else
        a[j.set k (j.getD k 0 - (padLeft v.shape a.ndim).getD k 0)]'(by
          rw [shape_insert?_single hk h] at hj
          have := getD_lt_of_inBounds_set (normalizeAxis_lt hk) hj
          exact hj.set_of_set (by lia)) := by
  obtain ⟨hi, V, hV, hA⟩ := insert?_single_eq_some hk h
  rw [getElem_of_insertAssemble_range (normalizeAxis_lt hk) (wrapIndex_le hi.1 hi.2)
    (shape_of_insertValues hV) hA]
  split
  · rfl
  · split
    · exact getElem_insertValues_padLeft (by simp [ndim]) hV _ _
    · rfl

theorem insertIndex_list_single {is : List Int} (hL : is.length ≠ 1) :
    (match InsertIndex.list is with
      | .scalar i => some (i, true)
      | .list [i] => some (i, false)
      | .list _ => none : Option (Int × Bool)) = none := by
  rcases is with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · simp at hL
  · rfl

/-- `insert` at a list of positions other than a single one, when it succeeds: the positions
`insertPositions` are valid, distinct or the axis of `a` has length `1`, and the result assembles `a`
and the values broadcast to their block. -/
theorem insert?_list_eq_some {a v r : NDArray α} {is : List Int} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (hL : is.length ≠ 1)
    (h : a.insert? (.list is) v (some ax) = some r) :
    ∃ pos, insertPositions (a.shape.getD k 0) is = some pos ∧ (pos.Nodup ∨ a.shape.getD k 0 = 1) ∧
      ∃ V, insertValues v (a.shape.set k is.length) = some V ∧ insertAssemble a V k pos = some r := by
  rw [insert?_some hk] at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · rename_i heq
    rw [insertIndex_list_single hL] at heq
    cases heq
  · split at h
    · cases h
    · rename_i pos hpos
      split at h
      · cases h
      · rename_i hc
        obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.1 h
        refine ⟨pos, hpos, ?_, V, hV, h⟩
        by_cases hnd : pos.Nodup
        · exact Or.inl hnd
        · right
          simpa [hnd] using hc

/-- The positions of `insert` for a list: one per position of the list, each in the axis of the
result. -/
theorem insertPositions_spec {N : Nat} {is : List Int} {pos : List Nat}
    (h : insertPositions N is = some pos) :
    pos.length = is.length ∧ ∀ p ∈ pos, p < N + is.length := by
  unfold insertPositions at h
  simp only at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨by simp, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have := List.all_eq_true.1 hall x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    lia
  · cases h

/-- The positions of `insert` for a list `is`, along an axis of length `N`, as NumPy computes them:
the position `r` is `is[r]` (plus `N` if negative), shifted by its rank in a stable sort of these
positions (`stableRank`: the number of smaller positions, plus the number of earlier equal ones),
plus `N + is.length` if still negative. -/
theorem getElem_of_insertPositions {N : Nat} {is : List Int} {pos : List Nat}
    (h : insertPositions N is = some pos) (r : Nat) (hr : r < pos.length) :
    ((pos[r] : Nat) : Int) =
      let adj := is.map fun i => if i < 0 then i + (N : Int) else i
      let p := adj.getD r 0 + (stableRank adj r : Int)
      if p < 0 then p + (N + is.length : Int) else p := by
  unfold insertPositions at h
  simp only at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h
    subst h
    have hr' : r < is.length := by simpa using hr
    simp only [List.getElem_map, List.getElem_range]
    rw [idxOf_argsortList _ (by simpa using hr')]
    have hmem : (List.map (fun p => if p < 0 then p + (N + is.length : Int) else p)
        (List.map (fun j => (List.map (fun i => if i < 0 then i + (N : Int) else i) is).getD j 0 +
          ((argsortList (fun x y => decide (x ≤ y))
            (List.map (fun i => if i < 0 then i + (N : Int) else i) is)).idxOf j : Int))
          (List.range is.length)))[r]'(by simpa using hr') ∈ _ := List.getElem_mem _
    have := List.all_eq_true.1 hall _ hmem
    simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [idxOf_argsortList _ (by simpa using hr')] at this
    lia
  · cases h

/-- The positions of `insert` for a list `is` are valid exactly when each of them, as computed by
NumPy (`getElem_of_insertPositions`), lies in the axis of the result, of length `N + is.length`. -/
theorem isSome_insertPositions_iff {N : Nat} {is : List Int} :
    (insertPositions N is).isSome ↔ ∀ r < is.length,
      let adj := is.map fun i => if i < 0 then i + (N : Int) else i
      let p := adj.getD r 0 + (stableRank adj r : Int)
      0 ≤ (if p < 0 then p + (N + is.length : Int) else p) ∧
        (if p < 0 then p + (N + is.length : Int) else p) < N + is.length := by
  unfold insertPositions
  simp only
  split
  · rename_i hall
    simp only [Option.isSome_some, true_iff]
    intro r hr
    have := List.all_eq_true.1 hall _ (List.getElem_mem (l := List.map (fun p => if p < 0 then
      p + (N + is.length : Int) else p) (List.map (fun j => (List.map (fun i => if i < 0 then
        i + (N : Int) else i) is).getD j 0 + ((argsortList (fun x y => decide (x ≤ y))
          (List.map (fun i => if i < 0 then i + (N : Int) else i) is)).idxOf j : Int))
          (List.range is.length))) (n := r) (by simpa using hr))
    simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [idxOf_argsortList _ (by simpa using hr)] at this
    exact this
  · rename_i hall
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro h
    apply hall
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range] at hr
    have := h r hr
    rw [idxOf_argsortList _ (by simpa using hr)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact this

/-- The shape of `insert` at a list of positions other than a single one: the shape of `a`, with one
more entry along the axis per position. -/
theorem shape_insert?_list {a v r : NDArray α} {is : List Int} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (hL : is.length ≠ 1)
    (h : a.insert? (.list is) v (some ax) = some r) :
    r.shape = a.shape.set k (a.shape.getD k 0 + is.length) := by
  obtain ⟨pos, hpos, -, V, hV, hA⟩ := insert?_list_eq_some hk hL h
  have hl := (insertPositions_spec hpos).1
  rw [shape_of_insertAssemble (normalizeAxis_lt hk) (by rw [shape_of_insertValues hV, hl]) hA, hl]

theorem inBounds_insert?_list_values {a v r : NDArray α} {is : List Int} {ax : Int} {k : Nat}
    {pos : List Nat} (hk : normalizeAxis a.ndim ax = some k) (hL : is.length ≠ 1)
    (hpos : insertPositions (a.shape.getD k 0) is = some pos)
    (h : a.insert? (.list is) v (some ax) = some r) {j : List Nat} (hj : InBounds j r.shape)
    (hp : j.getD k 0 ∈ pos) :
    InBounds (assignSource v.shape (j.set k ((NDArray.lastIdxOf? (j.getD k 0) pos).getD 0))) v.shape := by
  obtain ⟨pos', hpos', -, V, hV, -⟩ := insert?_list_eq_some hk hL h
  rw [hpos] at hpos'
  cases hpos'
  have hl := (insertPositions_spec hpos).1
  rw [shape_insert?_list hk hL h] at hj
  apply inBounds_assignSource (broadcastsTo_of_insertValues hV)
  apply hj.set_set
  cases hr : NDArray.lastIdxOf? (j.getD k 0) pos with
  | none => exact absurd hp (lastIdxOf?_eq_none_iff.1 hr)
  | some r => have := lt_of_lastIdxOf?_eq_some hr; simp; lia

theorem inBounds_insert?_list_input {a v r : NDArray α} {is : List Int} {ax : Int} {k : Nat}
    {pos : List Nat} (hk : normalizeAxis a.ndim ax = some k) (hL : is.length ≠ 1)
    (hpos : insertPositions (a.shape.getD k 0) is = some pos)
    (h : a.insert? (.list is) v (some ax) = some r) {j : List Nat} (hj : InBounds j r.shape)
    (hp : j.getD k 0 ∉ pos) :
    InBounds (j.set k (if pos.Nodup then ((List.range (j.getD k 0)).filter fun q => q ∉ pos).length
      else 0)) a.shape := by
  obtain ⟨pos', hpos', hnd, -⟩ := insert?_list_eq_some hk hL h
  rw [hpos] at hpos'
  cases hpos'
  obtain ⟨hl, hlt⟩ := insertPositions_spec hpos
  rw [shape_insert?_list hk hL h] at hj
  apply hj.set_of_set
  rw [← insertSource_of_not_mem hp]
  have := getD_lt_of_inBounds_set (normalizeAxis_lt hk) hj
  exact insertSource_lt_of_not_mem hnd (by rw [hl]; exact hlt) (by rw [hl]; exact this) hp

/-- The entries of `insert` at a list of positions other than a single one, along the axis `k`,
where `pos` are the positions of the inserted values in the result (`insertPositions`: each position
shifted by its rank in a stable sort of the positions, as NumPy does). At a position `p` of `pos`,
the value inserted last at `p` (`lastIdxOf?`), broadcast to its block (`assignSource`); at the other
positions, the entries of `a` in order: the entry at the number of earlier positions that are not in
`pos`. When positions coincide, the axis of `a` has length `1` and NumPy broadcasts its only entry. -/
theorem getElem_insert?_list {a v r : NDArray α} {is : List Int} {ax : Int} {k : Nat}
    {pos : List Nat} (hk : normalizeAxis a.ndim ax = some k) (hL : is.length ≠ 1)
    (hpos : insertPositions (a.shape.getD k 0) is = some pos)
    (h : a.insert? (.list is) v (some ax) = some r) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] =
      if hp : j.getD k 0 ∈ pos then
        v[assignSource v.shape (j.set k ((NDArray.lastIdxOf? (j.getD k 0) pos).getD 0))]'(
          inBounds_insert?_list_values hk hL hpos h hj hp)
      else
        a[j.set k (if pos.Nodup then ((List.range (j.getD k 0)).filter fun q => q ∉ pos).length
          else 0)]'(inBounds_insert?_list_input hk hL hpos h hj hp) := by
  obtain ⟨pos', hpos', hnd, V, hV, hA⟩ := insert?_list_eq_some hk hL h
  rw [hpos] at hpos'
  cases hpos'
  obtain ⟨hl, hlt⟩ := insertPositions_spec hpos
  have hVs : V.shape = a.shape.set k pos.length := by rw [shape_of_insertValues hV, hl]
  rw [getElem_of_insertAssemble (normalizeAxis_lt hk) hVs hA]
  have hjr := getD_lt_of_insertAssemble (normalizeAxis_lt hk) hVs hA hj
  by_cases hp : j.getD k 0 ∈ pos
  · obtain ⟨he, hge⟩ := insertSource_of_mem (N := a.shape.getD k 0) hp
    have hn : ¬ insertSource (a.shape.getD k 0) pos (j.getD k 0) < a.shape.getD k 0 := by lia
    simp only [hp, hn, ↓reduceDIte]
    rw [getElem_of_insertValues hV]
    exact getElem_congr (by rw [he]; congr 2; lia) _
  · have hs := insertSource_lt_of_not_mem hnd (by rw [hl]; exact hlt) hjr hp
    simp only [hp, hs, ↓reduceDIte]
    exact getElem_congr (by rw [insertSource_of_not_mem hp]) _

/-- `insert` without an axis inserts into the flattened array. -/
theorem insert?_none (a : NDArray α) (obj : InsertIndex) (v : NDArray α) :
    a.insert? obj v none = a.ravel.insert? obj v (some 0) := by
  have h0 : normalizeAxis a.ravel.ndim 0 = some 0 := by
    simp [normalizeAxis, ndim, ravel, flatten, reshape]
  unfold insert?
  rw [deleteTarget_some a.ravel h0]
  rfl

theorem length_set_ndim (a : NDArray α) (k x : Nat) : (a.shape.set k x).length = a.ndim := by
  rw [List.length_set]; rfl

theorem isSome_insertAssemble {arr V : NDArray α} {k : Nat} {pos : List Nat} (hk : k < arr.ndim)
    (hV : V.shape = arr.shape.set k pos.length) : (insertAssemble arr V k pos).isSome := by
  rw [insertAssemble_eq_take hk hV]; rfl

/-- `insert` at a scalar position `i` along an axis of length `N` succeeds exactly when `i` is in
`[-N, N]` and the values, padded with leading axes of length `1` to the axes of `a` and with their
first axis moved to `k`, broadcast to their block (after removing extra leading axes of length
`1`). -/
theorem isSome_insert?_scalar_iff {a v : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) :
    (a.insert? (.scalar i) v (some ax)).isSome ↔
      (-(a.shape.getD k 0 : Int) ≤ i ∧ i ≤ a.shape.getD k 0) ∧
      BroadcastsTo (stripOnes (permuteShape (padLeft v.shape a.ndim)
        (moveaxisPerm (padLeft v.shape a.ndim).length 0 k)) a.ndim)
        (a.shape.set k ((padLeft v.shape a.ndim).getD 0 0)) := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hi, V, hV, -⟩ := insert?_scalar_eq_some hk hr
    have hv := broadcastsTo_of_insertValues hV
    simp only [shape_permuteDims, shape_reshape, ndim_reshape_eq, length_set_ndim] at hv
    exact ⟨hi, hv⟩
  · rintro ⟨hi, hv⟩
    rw [insert?_some hk]
    simp only [Option.bind_eq_bind]
    have hc : ¬ (i < -(a.shape.getD k 0 : Int) ∨ i > a.shape.getD k 0) := by lia
    have hv' : BroadcastsTo (stripOnes ((v.reshape (padLeft v.shape a.ndim) (size_padLeft _ _)).permuteDims
        (moveaxisPerm (v.reshape (padLeft v.shape a.ndim) (size_padLeft _ _)).ndim 0 k)
        (isPermutation_moveaxisPerm_zero (lt_ndim_reshape_padLeft v (normalizeAxis_lt hk)))).shape
        (a.shape.set k ((padLeft v.shape a.ndim).getD 0 0)).length)
        (a.shape.set k ((padLeft v.shape a.ndim).getD 0 0)) := by
      simpa only [shape_permuteDims, shape_reshape, ndim_reshape_eq, length_set_ndim] using hv
    simp only [hc, ↓reduceIte, moveaxis?_zero_eq _ (lt_ndim_reshape_padLeft v (normalizeAxis_lt hk)),
      Option.bind_some, getD_shape_moveaxis_insert v (normalizeAxis_lt hk), insertValues_eq hv']
    exact isSome_insertAssemble (normalizeAxis_lt hk) (by simp)

/-- `insert` at a list of one position `[i]` along an axis of length `N` succeeds exactly when `i`
is in `[-N, N]` and the values, padded with leading axes of length `1` to the axes of `a`, broadcast
to their block (after removing extra leading axes of length `1`). -/
theorem isSome_insert?_single_iff {a v : NDArray α} {i ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) :
    (a.insert? (.list [i]) v (some ax)).isSome ↔
      (-(a.shape.getD k 0 : Int) ≤ i ∧ i ≤ a.shape.getD k 0) ∧
      BroadcastsTo (stripOnes (padLeft v.shape a.ndim) a.ndim)
        (a.shape.set k ((padLeft v.shape a.ndim).getD k 0)) := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hi, V, hV, -⟩ := insert?_single_eq_some hk hr
    have hv := broadcastsTo_of_insertValues hV
    simp only [shape_reshape, length_set_ndim] at hv
    exact ⟨hi, hv⟩
  · rintro ⟨hi, hv⟩
    rw [insert?_some hk]
    simp only [Option.bind_eq_bind]
    have hc : ¬ (i < -(a.shape.getD k 0 : Int) ∨ i > a.shape.getD k 0) := by lia
    have hv' : BroadcastsTo (stripOnes (v.reshape (padLeft v.shape a.ndim) (size_padLeft _ _)).shape
        (a.shape.set k ((padLeft v.shape a.ndim).getD k 0)).length)
        (a.shape.set k ((padLeft v.shape a.ndim).getD k 0)) := by
      simpa only [shape_reshape, length_set_ndim] using hv
    simp only [hc, ↓reduceIte, Bool.false_eq_true, Option.bind_some, shape_reshape,
      insertValues_eq hv']
    exact isSome_insertAssemble (normalizeAxis_lt hk) (by simp)

/-- `insert` at a list of positions other than a single one succeeds exactly when the positions
are valid (`insertPositions`), distinct unless the axis of `a` has length `1`, and the values
broadcast to their block (one entry per position along the axis, after removing extra leading axes
of length `1`). -/
theorem isSome_insert?_list_iff {a v : NDArray α} {is : List Int} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (hL : is.length ≠ 1) :
    (a.insert? (.list is) v (some ax)).isSome ↔
      ∃ pos, insertPositions (a.shape.getD k 0) is = some pos ∧ (pos.Nodup ∨ a.shape.getD k 0 = 1) ∧
        BroadcastsTo (stripOnes v.shape a.ndim) (a.shape.set k is.length) := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨pos, hpos, hnd, V, hV, -⟩ := insert?_list_eq_some hk hL hr
    have hv := broadcastsTo_of_insertValues hV
    rw [length_set_ndim] at hv
    exact ⟨pos, hpos, hnd, hv⟩
  · rintro ⟨pos, hpos, hnd, hv⟩
    rw [insert?_some hk]
    simp only [Option.bind_eq_bind, insertIndex_list_single hL, hpos]
    have hc : (!decide pos.Nodup && a.shape.getD k 0 != 1) = false := by
      rcases hnd with hnd | hnd
      · simp [hnd]
      · simp only [hnd, bne_self_eq_false, Bool.and_false]
    have hv' : BroadcastsTo (stripOnes v.shape (a.shape.set k is.length).length)
        (a.shape.set k is.length) := by rwa [length_set_ndim]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, insertValues_eq hv', Option.bind_some]
    exact isSome_insertAssemble (normalizeAxis_lt hk) (by simp [(insertPositions_spec hpos).1])

/-! ### `take` of a list of positions -/

/-- The shape of the `take` of a list of positions along `k`: the shape of `a`, with one entry per
position along `k`. -/
theorem shape_take_keepIndices (a : NDArray α) (keep : List Nat) (k : Nat) (hk : k < a.ndim)
    (h : IndicesIn (keepIndices keep) (a.shape.getD k 0)) :
    (a.take (keepIndices keep) k hk h).shape = a.shape.set k keep.length := by
  rw [shape_take, shape_keepIndices, takeShape_singleton hk]

theorem lt_of_keepIndices_valid {keep : List Nat} {n : Nat} (h : IndicesIn (keepIndices keep) n)
    {r : Nat} (hr : r < keep.length) : keep[r] < n := by
  have hmem : ((keep[r] : Nat) : Int) ∈ (keepIndices keep).toList := by
    simp only [keepIndices, NDArray.toList, NDArray.toArray_ofArray, List.toList_toArray,
      List.mem_map]
    exact ⟨_, List.getElem_mem hr, rfl⟩
  have := (h _ hmem).2
  lia

/-- The entry of the `take` of a list of positions along `k`: the entry of `a` with the coordinate
`k` replaced by the position it designates. -/
theorem getElem_take_keepIndices (a : NDArray α) (keep : List Nat) (k : Nat) (hk : k < a.ndim)
    (h : IndicesIn (keepIndices keep) (a.shape.getD k 0)) (j : List Nat)
    (hj : InBounds j (a.take (keepIndices keep) k hk h).shape) :
    (a.take (keepIndices keep) k hk h)[j] =
      a[j.set k (keep[j.getD k 0]'(by
        rw [shape_take_keepIndices] at hj; exact getD_lt_of_inBounds_set hk hj))]'(by
        rw [shape_take_keepIndices] at hj
        exact hj.set_of_set (lt_of_keepIndices_valid h _)) := by
  have hjs := hj
  rw [shape_take_keepIndices] at hjs
  have hjr := getD_lt_of_inBounds_set hk hjs
  have hjl : k < j.length := by rw [hjs.length_eq, List.length_set]; exact hk
  rw [getElem_take]
  apply getElem_congr
  have hn : (keepIndices keep).ndim = 1 := rfl
  have hd : (j.drop k).take 1 = [j.getD k 0] := by
    rw [List.drop_eq_getElem_cons hjl, getD_eq_getElem' hjl]; rfl
  have e : (keepIndices keep)[(j.drop k).take 1]'(by
        rw [hd]; simpa [InBounds] using hjr) = ((keep[j.getD k 0]'hjr : Nat) : Int) := by
    rw [← getElem_keepIndices keep (j.getD k 0) (by simpa [InBounds] using hjr)]
    exact getElem_congr hd _
  simp only [hn, e, List.set_eq_take_append_cons_drop, wrapIndex, hjl, ↓reduceIte,
    Int.natCast_nonneg, Int.not_lt.2, Int.toNat_natCast]

/-! ### `delete` -/

/-- `delete` without an axis deletes from the flattened array. -/
theorem delete?_none (a : NDArray α) (obj : List Int) :
    a.delete? obj none = a.ravel.delete? obj (some 0) := by
  have h0 : normalizeAxis a.ravel.ndim 0 = some 0 := by
    simp [normalizeAxis, ndim, ravel, flatten, reshape]
  unfold delete?
  rw [deleteTarget_some a.ravel h0]
  rfl

/-- `deleteMask` without an axis deletes from the flattened array. -/
theorem deleteMask?_none (a : NDArray α) (mask : List Bool) :
    a.deleteMask? mask none = a.ravel.deleteMask? mask (some 0) := by
  have h0 : normalizeAxis a.ravel.ndim 0 = some 0 := by
    simp [normalizeAxis, ndim, ravel, flatten, reshape]
  unfold deleteMask?
  rw [deleteTarget_some a.ravel h0]
  rfl

theorem deleteTarget_none_axis (a : NDArray α) {ax : Int} (h : normalizeAxis a.ndim ax = none) :
    a.deleteTarget (some ax) = none := by
  unfold deleteTarget
  dsimp only
  split
  · rename_i k h'; rw [h] at h'; cases h'
  · rfl

/-- `delete` fails on an invalid axis. -/
theorem delete?_eq_none_of_axis (a : NDArray α) (obj : List Int) {ax : Int}
    (h : normalizeAxis a.ndim ax = none) : a.delete? obj (some ax) = none := by
  unfold delete?; rw [deleteTarget_none_axis a h]; rfl

/-- `delete` along an axis of length `N` succeeds exactly when the positions lie in `[-N, N)`. -/
theorem isSome_delete?_iff (a : NDArray α) (obj : List Int) {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) :
    (a.delete? obj (some ax)).isSome ↔
      ∀ i ∈ obj, -(a.shape.getD k 0 : Int) ≤ i ∧ i < a.shape.getD k 0 := by
  cases hv : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0)
  · rw [delete?_eq_none a obj hk hv]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hall
    have : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0) = true :=
      List.all_eq_true.2 fun i hi => by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hall i hi
    rw [hv] at this; cases this
  · rw [delete?_eq a obj hk hv]
    simp only [Option.isSome_some, true_iff]
    intro i hi
    simpa using List.all_eq_true.1 hv i hi

/-- The shape of `delete` along the axis `k`: one entry per remaining position along `k`. -/
theorem shape_delete? {a r : NDArray α} {obj : List Int} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.delete? obj (some ax) = some r) :
    r.shape = a.shape.set k (deleteKeep (a.shape.getD k 0) obj).length := by
  cases hv : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0)
  · rw [delete?_eq_none a obj hk hv] at h; cases h
  · rw [delete?_eq a obj hk hv, Option.some.injEq] at h
    rw [← h, shape_take_keepIndices]

/-- The entries of `delete` along the axis `k`: the entry at `j` is the entry of `a` at the
`j[k]`-th remaining position along `k` (`deleteKeep`: the positions that are not deleted, in
increasing order, `mem_deleteKeep`, `pairwise_deleteKeep`). -/
theorem getElem_delete? {a r : NDArray α} {obj : List Int} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.delete? obj (some ax) = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = a[j.set k ((deleteKeep (a.shape.getD k 0) obj)[j.getD k 0]'(by
        rw [shape_delete? hk h] at hj; exact getD_lt_of_inBounds_set (normalizeAxis_lt hk) hj))]'(by
        rw [shape_delete? hk h] at hj
        exact hj.set_of_set (lt_of_mem_deleteKeep _ (List.getElem_mem _))) := by
  cases hv : obj.all (fun i => -(a.shape.getD k 0 : Int) ≤ i && i < a.shape.getD k 0)
  · rw [delete?_eq_none a obj hk hv] at h; cases h
  · rw [delete?_eq a obj hk hv, Option.some.injEq] at h
    subst h
    rw [getElem_take_keepIndices]

/-- `deleteMask` fails on an invalid axis. -/
theorem deleteMask?_eq_none_of_axis (a : NDArray α) (mask : List Bool) {ax : Int}
    (h : normalizeAxis a.ndim ax = none) : a.deleteMask? mask (some ax) = none := by
  unfold deleteMask?; rw [deleteTarget_none_axis a h]; rfl

/-- `deleteMask` along an axis succeeds exactly when the mask has the length of the axis. -/
theorem isSome_deleteMask?_iff (a : NDArray α) (mask : List Bool) {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) :
    (a.deleteMask? mask (some ax)).isSome ↔ mask.length = a.shape.getD k 0 := by
  by_cases hm : mask.length = a.shape.getD k 0
  · simp [deleteMask?_eq a mask hk hm, hm]
  · simp only [hm, iff_false]
    unfold deleteMask?
    rw [deleteTarget_some a hk]
    simp only [Option.bind_eq_bind, Option.bind_some, hm, ↓reduceDIte, Option.isSome_none,
      Bool.false_eq_true, not_false_eq_true]

/-- The shape of `deleteMask` along the axis `k`: one entry per position where the mask is false. -/
theorem shape_deleteMask? {a r : NDArray α} {mask : List Bool} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.deleteMask? mask (some ax) = some r) :
    r.shape = a.shape.set k (maskKeep mask).length := by
  have hm := (isSome_deleteMask?_iff a mask hk).1 (by rw [h]; rfl)
  rw [deleteMask?_eq a mask hk hm, Option.some.injEq] at h
  rw [← h, shape_take_keepIndices]

/-- The entries of `deleteMask` along the axis `k`: the entry at `j` is the entry of `a` at the
`j[k]`-th position where the mask is false (`maskKeep`, `mem_maskKeep`, `pairwise_maskKeep`). -/
theorem getElem_deleteMask? {a r : NDArray α} {mask : List Bool} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.deleteMask? mask (some ax) = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = a[j.set k ((maskKeep mask)[j.getD k 0]'(by
        rw [shape_deleteMask? hk h] at hj; exact getD_lt_of_inBounds_set (normalizeAxis_lt hk) hj))]'(by
        rw [shape_deleteMask? hk h] at hj
        have hm := (isSome_deleteMask?_iff a mask hk).1 (by rw [h]; rfl)
        exact hj.set_of_set (hm ▸ lt_of_mem_maskKeep _ (List.getElem_mem _))) := by
  have hm := (isSome_deleteMask?_iff a mask hk).1 (by rw [h]; rfl)
  rw [deleteMask?_eq a mask hk hm, Option.some.injEq] at h
  subst h
  rw [getElem_take_keepIndices]

/-! ### `append` -/

/-- `append` along an axis succeeds exactly when the axis is valid and the shapes agree outside it. -/
theorem isSome_append?_iff (a v : NDArray α) {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) :
    (a.append? v (some ax)).isSome ↔ v.shape.set k 0 = a.shape.set k 0 := by
  rw [append?_some]
  by_cases hc : ConcatCompat (shapes [a, v]) k
  · rw [concat?_some_eq (show normalizeAxis (([a, v] : List (NDArray α)).headD default).ndim ax = some k
      from hk) hc]
    simp only [Option.isSome_some, true_iff]
    exact hc.2 _ (by simp)
  · simp only [concat?, hk, hc, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    intro he
    exact hc ⟨normalizeAxis_lt hk, fun t ht => by simp at ht; rw [ht]; exact he⟩

theorem concatCompat_of_append? {a v r : NDArray α} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.append? v (some ax) = some r) :
    ConcatCompat (shapes [a, v]) k :=
  ⟨normalizeAxis_lt hk, fun t ht => by
    simp at ht
    rw [ht]
    exact (isSome_append?_iff a v hk).1 (by rw [h]; rfl)⟩

theorem append?_eq_concat {a v r : NDArray α} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.append? v (some ax) = some r) :
    r = concat [a, v] k (concatCompat_of_append? hk h) := by
  rw [append?_some, concat?_some_eq (show normalizeAxis (([a, v] : List (NDArray α)).headD default).ndim
    ax = some k from hk) (concatCompat_of_append? hk h), Option.some.injEq] at h
  exact h.symm

/-- The shape of `append` along the axis `k`: the shape of `a`, with the lengths of `a` and `v`
along `k` added. -/
theorem shape_append? {a v r : NDArray α} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.append? v (some ax) = some r) :
    r.shape = a.shape.set k (a.shape.getD k 0 + v.shape.getD k 0) := by
  rw [append?_eq_concat hk h, shape_concat_pair]

/-- The entries of `append` along the axis `k`: those of `a`, then those of `v` along `k`. -/
theorem getElem_append? {a v r : NDArray α} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) (h : a.append? v (some ax) = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = if hlt : j.getD k 0 < a.shape.getD k 0 then
        a[j]'(by rw [shape_append? hk h] at hj; exact hj.of_set hlt)
      else v[j.set k (j.getD k 0 - a.shape.getD k 0)]'(by
        rw [shape_append? hk h] at hj
        have := getD_lt_of_inBounds_set (normalizeAxis_lt hk) hj
        have hvs : v.shape = a.shape.set k (v.shape.getD k 0) :=
          ConcatCompat.pair_shape (concatCompat_of_append? hk h : ConcatCompat [a.shape, v.shape] k)
        rw [hvs]
        exact hj.set_set (by lia)) := by
  rw [getElem_of_eq (append?_eq_concat hk h), getElem_concat_pair]

/-- `append` without an axis always succeeds: the entries of `a`, then those of `v`, in row-major
order. -/
theorem append?_none_eq (a v : NDArray α) :
    ∃ r, a.append? v none = some r ∧ r.shape = [a.shape.size + v.shape.size] ∧
      r.toArray = a.toArray ++ v.toArray := by
  have hk : normalizeAxis a.ravel.ndim (0 : Int) = some 0 := by
    simp [normalizeAxis, ndim, ravel, flatten, reshape]
  have hc : ConcatCompat (shapes [a.ravel, v.ravel]) 0 :=
    ⟨by simp [ravel, flatten, reshape], fun t ht => by
      simp at ht; rw [ht]; simp [ravel, flatten, reshape]⟩
  have e : a.append? v none = some (concat [a.ravel, v.ravel] 0 hc) := by
    rw [append?_none, concat?_some_eq (show normalizeAxis (([a.ravel, v.ravel] : List (NDArray α)).headD
      default).ndim (0 : Int) = some 0 from hk) hc]
  have hsh : (concat [a.ravel, v.ravel] 0 hc).shape = [a.shape.size + v.shape.size] := by
    rw [shape_concat_pair]; simp [ravel, flatten, reshape]
  refine ⟨_, e, hsh, ?_⟩
  apply Array.ext
  · rw [size_toArray, hsh]; simp
  · intro p h1 h2
    have hp : p < a.shape.size + v.shape.size := by
      rw [size_toArray, hsh] at h1; simpa using h1
    rw [NDArray.getElem_toArray]
    have hu : Shape.unflattenIndex (concat [a.ravel, v.ravel] 0 hc).shape p = [p] := by
      rw [hsh]; simp [Shape.unflattenIndex]
    rw [getElem_congr hu, getElem_concat_pair]
    by_cases hpa : p < a.shape.size
    · have hpa' : [p].getD 0 0 < a.ravel.shape.getD 0 0 := by simpa [ravel, flatten, reshape] using hpa
      simp only [hpa', ↓reduceDIte]
      rw [getElem_eq_toArray]
      simp [ravel, flatten, reshape, Array.getElem_append_left (show p < a.toArray.size by simpa using hpa)]
      rfl
    · have hpa' : ¬ [p].getD 0 0 < a.ravel.shape.getD 0 0 := by simpa [ravel, flatten, reshape] using hpa
      simp only [hpa', ↓reduceDIte]
      rw [getElem_eq_toArray]
      simp [ravel, flatten, reshape, Array.getElem_append_right (show a.toArray.size ≤ p by simp; lia)]
      rfl

end NDArray

end Numeric
