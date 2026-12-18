/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
import all Init.Data.List.Sort.Basic

/-!
# Lists

Facts about `List`: insertion and erasure at an index, `take`/`drop`, `getD`, filters, `idxOf`,
`mergeSort`, `zipIdx`.

These results are about Lean core's definitions only: they mention none of Numeric's definitions,
and this file imports only Lean core and the other files of `Numeric/ForLean`. They are named in
core's namespace `List`, as candidates for Lean core. `List.isSome_mapM` is a copy of Batteries'
lemma, with the same name and signature: Lean accepts a theorem that two imported modules declare
with the same statement, so a project can import both Numeric and Batteries.
-/

@[expose] public section

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

namespace List

/-- Permuting a list of integers keeps its sum: the `Int` counterpart of core's
`List.Perm.sum_nat`. -/
theorem Perm.sum_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; lia
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- A list is its entries before position `k`, its entry `k`, and its entries after `k`. -/
theorem take_append_getElem_cons_drop {β : Type u} (s : List β) {k : Nat} (hk : k < s.length) :
    s.take k ++ s[k] :: s.drop (k + 1) = s := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- Inserting `x` at a position `k ≤ l.length` puts it between the first `k` entries and the
others. -/
theorem insertIdx_eq_take_append_cons_drop {β : Type u} {x : β} :
    ∀ {l : List β} {k : Nat}, k ≤ l.length → l.insertIdx k x = l.take k ++ x :: l.drop k
  | l, 0, _ => by simp [List.insertIdx_zero]
  | a :: l, k + 1, h => by
    rw [List.insertIdx_succ_cons, insertIdx_eq_take_append_cons_drop (by simp at h; lia)]
    simp
  | [], _ + 1, h => by simp at h

/-- Keeping the values of `f` on `0, …, n - 1` gives `List.ofFn g` when `f k = some (g k)` for
every `k < n`. -/
theorem filterMap_range_eq_ofFn {β : Type v} {n : Nat} (f : Nat → Option β) (g : Fin n → β)
    (h : ∀ k : Fin n, f k = some (g k)) : (List.range n).filterMap f = List.ofFn g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.ofFn_succ_last,
      ih (fun k => g k.castSucc) (fun k => h k.castSucc)]
    have := h (Fin.last n)
    simp only [Fin.val_last] at this
    simp [this]

/-- Every pair of `List.zip m m` has equal components, so it satisfies `x.1 == x.2 || x.2 == 0`. -/
theorem all_zip_self_beq_or_beq_zero (m : List Nat) :
    (List.zip m m).all (fun (x : Nat × Nat) => x.1 == x.2 || x.2 == 0) = true := by
  induction m with
  | nil => rfl
  | cons k m ih => simp [ih]

/-- `l.mapM f` is `some l'` exactly when `l'` has the length of `l` and `f` sends each entry of `l`
to `some` of the entry of `l'` at the same position. -/
theorem mapM_eq_some_iff {β γ : Type u} {f : β → Option γ} : {l : List β} → {l' : List γ} →
    (l.mapM f = some l' ↔ ∃ h : l'.length = l.length, ∀ (i : Nat) (hi : i < l.length),
      f l[i] = some (l'[i]'(h ▸ hi)))
  | [], [] => by simp
  | [], _ :: _ => by simp
  | x :: l, l' => by
    rw [List.mapM_cons]
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨y, hy, ys, hys, rfl⟩
      obtain ⟨hl, hall⟩ := mapM_eq_some_iff.1 hys
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hy
      | succ i => simpa using hall i (by simpa using hi)
    · rintro ⟨hl, hall⟩
      cases l' with
      | nil => simp at hl
      | cons y ys =>
        refine ⟨y, hall 0 (by simp), ys, ?_, rfl⟩
        exact mapM_eq_some_iff.2 ⟨by simpa using hl, fun i hi => hall (i + 1) (by simpa using hi)⟩

-- Copied from Batteries (Batteries/Data/List/Lemmas.lean) with the same name and signature;
-- remove once it is in core.
/-- `l.mapM f` succeeds exactly when `f` succeeds on every entry of `l`. -/
@[simp] theorem isSome_mapM.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → Option β}
    {l : List α} : (l.mapM f).isSome ↔ ∀ a ∈ l, (f a).isSome := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.mapM_cons]
    simp only [List.forall_mem_cons]
    cases hfx : f x <;> cases hl : l.mapM f <;> simp_all

/-- In the positions `p < n` where `P` holds, the position `p` comes after the positions below it
where `P` holds. -/
theorem getElem_filter_range_length_filter_range {P : Nat → Bool} {n p : Nat} (hp : p < n)
    (hP : P p = true) :
    ∃ h : ((List.range p).filter P).length < ((List.range n).filter P).length,
      ((List.range n).filter P)[((List.range p).filter P).length] = p := by
  have e : (List.range n).filter P = ((List.range p).filter P ++ [p]) ++
      ((List.range (n - (p + 1))).map (p + 1 + ·)).filter P := by
    conv => lhs; rw [show n = (p + 1) + (n - (p + 1)) by lia, List.range_add]
    rw [List.filter_append, List.range_succ, List.filter_append]
    simp [hP]
  have hl : ((List.range p).filter P).length < ((List.range n).filter P).length := by
    rw [e]; simp
  refine ⟨hl, ?_⟩
  simp only [_root_.getElem_congr_coll e]
  rw [List.getElem_append_left (by simp)]
  simp

/-- The last entry of a list of numbers, `0` for the empty list, is its entry at
`j.length - 1`. -/
theorem getD_getLast? (j : List Nat) : j.getLast?.getD 0 = j.getD (j.length - 1) 0 := by
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- The last entry of `j.dropLast`, for a list `j` of at least two numbers, is the entry of `j` at
`j.length - 2`. -/
theorem getD_getLast?_dropLast {j : List Nat} (hj : 2 ≤ j.length) :
    j.dropLast.getLast?.getD 0 = j.getD (j.length - 2) 0 := by
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  simp only [List.length_dropLast]
  have h2 : j.length - 1 - 1 < j.length - 1 := by lia
  simp only [h2, ↓reduceIte]
  congr 2

/-- The position of `k < n` in `0, …, n - 1` is `k`. -/
theorem idxOf_range {n k : Nat} (hk : k < n) : (List.range n).idxOf k = k := by
  have h := List.nodup_range.idxOf_getElem k (by simpa using hk)
  simpa using h

/-- In a list without duplicates, `x` comes before `y` when `[x, y]` is a sublist. -/
theorem idxOf_lt_idxOf_of_pair_sublist {x y : Nat} : {l : List Nat} → l.Nodup →
    [x, y].Sublist l → l.idxOf x < l.idxOf y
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
      have := idxOf_lt_idxOf_of_pair_sublist (List.nodup_cons.1 hnd).2 h
      lia
    | cons_cons _ h =>
      have hy : y ∈ l := h.subset (by simp)
      have hya : x ≠ y := fun e => ha (e ▸ hy)
      simp only [List.idxOf_cons, beq_iff_eq, hya, ↓reduceIte, BEq.rfl]
      lia

/-- The first `c` entries of a list without duplicates are its entries at a position below `c`. -/
theorem take_eq_filter_idxOf_lt : {l : List Nat} → l.Nodup → (c : Nat) →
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
    rw [take_eq_filter_idxOf_lt (List.nodup_cons.1 hnd).2 c]
    apply List.filter_congr
    intro x hx
    have hxa : a ≠ x := fun e => ha (e ▸ hx)
    simp only [List.idxOf_cons, beq_iff_eq, hxa, ↓reduceIte, decide_eq_decide]
    lia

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

/-- When the distinct positions all lie below `p`, the positions below `p` that are not among them
number `p` minus their number. -/
theorem length_filter_range_not_mem_of_forall_lt {p : Nat} {pos : List Nat} (hnd : pos.Nodup)
    (hpos : ∀ q ∈ pos, q < p) :
    ((List.range p).filter fun q => q ∉ pos).length = p - pos.length := by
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

/-- The numbers `idx, …, idx + m - 1` are those in `[idx, idx + m)`. -/
theorem mem_map_add_range {idx m p : Nat} :
    p ∈ (List.range m).map (idx + ·) ↔ idx ≤ p ∧ p < idx + m := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨q, hq, rfl⟩; lia
  · rintro ⟨h1, h2⟩; exact ⟨p - idx, by lia, by lia⟩

/-- The numbers `idx, …, idx + m - 1` are distinct. -/
theorem nodup_map_add_range (idx m : Nat) : ((List.range m).map (idx + ·)).Nodup :=
  List.pairwise_map.2 (List.nodup_range.imp fun h e => h (Nat.add_left_cancel e))

/-- Writing at position `k` the entry already there, `0` past the end, does not change a list of
numbers. -/
theorem set_getD_self (j : List Nat) (k : Nat) : j.set k (j.getD k 0) = j := by
  by_cases hk : k < j.length
  · rw [← List.getElem_eq_getD (h := hk) 0, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by lia)

/-- The entry at position `k < j.length` of `j.set k x` is `x`. -/
theorem getD_set_self {j : List Nat} {k : Nat} (hk : k < j.length) (x : Nat) :
    (j.set k x).getD k 0 = x := by
  rw [← List.getElem_eq_getD (h := by simpa using hk) 0, List.getElem_set_self]

/-- A value of `xs`, or a value below `init`, is below the fold of `max m (v + 1)`. -/
theorem lt_foldl_max_add_one {v : Nat} : ∀ (xs : List Nat) (init : Nat), v ∈ xs ∨ v < init →
    v < xs.foldl (fun m v => max m (v + 1)) init
  | [], init, h => by simpa using h
  | u :: xs, init, h => by
    simp only [List.foldl_cons]
    apply lt_foldl_max_add_one
    simp only [List.mem_cons] at h
    rcases h with (rfl | h) | h
    · right; lia
    · left; exact h
    · right; lia

/-- The fold of `fun a b => if b < a then b else a` from `v` over `rest` is one of `v :: rest` and
at most all of them: it is their minimum. -/
theorem foldl_ite_lt_mem_and_le (rest : List Int) : ∀ v : Int,
    rest.foldl (fun a b => if b < a then b else a) v ∈ v :: rest ∧
      ∀ w ∈ v :: rest, rest.foldl (fun a b => if b < a then b else a) v ≤ w := by
  induction rest with
  | nil => intro v; simp
  | cons u rest ih =>
    intro v
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if u < v then u else v)
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons] at h1 ⊢
      by_cases huv : u < v
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · exact h2 w (List.mem_cons_of_mem _ hw)

/-- The fold of `fun a b => if a < b then b else a` from `v` over `rest` is one of `v :: rest` and
at least all of them: it is their maximum. -/
theorem foldl_ite_gt_mem_and_le (rest : List Int) : ∀ v : Int,
    rest.foldl (fun a b => if a < b then b else a) v ∈ v :: rest ∧
      ∀ w ∈ v :: rest, w ≤ rest.foldl (fun a b => if a < b then b else a) v := by
  induction rest with
  | nil => intro v; simp
  | cons u rest ih =>
    intro v
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if v < u then u else v)
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons] at h1 ⊢
      by_cases huv : v < u
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · exact h2 w (List.mem_cons_of_mem _ hw)

/-- Erasing the entry at a position and inserting `x` there writes `x` at that position. -/
theorem insertIdx_eraseIdx_eq_set {β : Type u} {j : List β} {axis : Nat} (h : axis < j.length)
    (x : β) : (j.eraseIdx axis).insertIdx axis x = j.set axis x := by
  apply List.ext_getElem
  · simp [List.length_insertIdx, List.length_eraseIdx_of_lt h]; lia
  · intro k h1 h2
    simp only [List.getElem_insertIdx, List.getElem_eraseIdx, List.getElem_set]
    split
    · split
      · lia
      · rfl
    · split
      · rename_i h3 h4; simp only [h4, ↓reduceIte]
      · split
        · lia
        · split
          · lia
          · congr 1; lia

/-- The remainders of the entries of a list of numbers by `1` are all `0`. -/
theorem zipWith_mod_replicate_one : (j : List Nat) →
    List.zipWith (· % ·) j (List.replicate j.length 1) = List.replicate j.length 0
  | [] => rfl
  | x :: j => by simp [List.replicate_succ, zipWith_mod_replicate_one j, Nat.mod_one]

/-- Inserting an entry that the filter rejects does not change the filtered list. -/
theorem filter_insertIdx_of_neg {q : β → Bool} {x : β} (hx : q x = false) (l : List β) (i : Nat) :
    (l.insertIdx i x).filter q = l.filter q := by
  by_cases hi : i ≤ l.length
  · rw [insertIdx_eq_take_append_cons_drop hi, List.filter_append, List.filter_cons, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← List.filter_append, List.take_append_drop]
  · rw [List.insertIdx_of_length_lt (by lia)]

/-- Inserting entries that the filter rejects does not change the filtered list. -/
theorem filter_foldl_insertIdx_of_neg {q : β → Bool} : ∀ (ps : List (Nat × β)) (base : List β),
    (∀ p ∈ ps, q p.2 = false) →
    (ps.foldl (fun l p => l.insertIdx p.1 p.2) base).filter q = base.filter q
  | [], _, _ => rfl
  | p :: ps, base, h => by
    simp only [List.foldl_cons]
    rw [filter_foldl_insertIdx_of_neg ps _ (fun r hr => h r (List.mem_cons_of_mem _ hr)),
      filter_insertIdx_of_neg (h p List.mem_cons_self)]

/-- In a strictly increasing list of numbers below `n`, the entry `k` leaves room for the
`length - k` entries from it on. -/
theorem getElem_add_le_of_pairwise_lt {l : List Nat} {n : Nat} (hl : l.Pairwise (· < ·))
    (hn : ∀ x ∈ l, x < n) (k : Nat) (hk : k < l.length) : l[k] + (l.length - k) ≤ n := by
  have step : ∀ j, (hj : k + j < l.length) → l[k] + j ≤ l[k + j] := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by lia)
      have h2 : l[k + j] < l[k + j + 1] :=
        List.pairwise_iff_getElem.1 hl (k + j) (k + j + 1) (by lia) hj (by lia)
      have e : k + (j + 1) = k + j + 1 := by lia
      simp only [e]
      lia
  have h1 := step (l.length - 1 - k) (by lia)
  have h2 := hn _ (List.getElem_mem (show k + (l.length - 1 - k) < l.length by lia))
  lia

/-- Erasing `p < n` from `0, …, n - 1` leaves `n - 1` numbers. -/
theorem length_erase_range {n p : Nat} (hp : p < n) :
    ((List.range n).erase p).length = n - 1 := by
  rw [List.erase_range]; simp; lia

/-- The entry `k` of `0, …, n - 1` with `p < n` erased is `k` below `p` and `k + 1` from `p` on. -/
theorem getElem_erase_range {n p k : Nat} (hp : p < n)
    (hk : k < ((List.range n).erase p).length) :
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

/-- Inserting `x` at the position `i.length` appends it. -/
theorem insertIdx_eq_append_singleton {i : List Nat} {m : Nat} (h : i.length = m) (x : Nat) :
    i.insertIdx m x = i ++ [x] := by
  subst h; exact List.insertIdx_length_self

/-- Erasing `n - 1` from `0, …, n - 1` and appending it gives `0, …, n - 1` back. -/
theorem erase_range_sub_one_append_singleton {n : Nat} (hn : n ≠ 0) :
    (List.range n).erase (n - 1) ++ [n - 1] = List.range n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  rw [List.erase_range, Nat.add_sub_cancel, Nat.min_eq_right (by lia),
    show m + 1 - (m + 1) = 0 by lia, List.range'_zero, List.append_nil, List.range_succ]

/-- Inserting `y` before the last entry `x` of `l ++ [x]` gives `l ++ [y, x]`. -/
theorem insertIdx_length_append_singleton (l : List Nat) (x y : Nat) :
    (l ++ [x]).insertIdx l.length y = l ++ [y, x] := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [ih]

/-- Reading a list of numbers at each of its positions gives the list. -/
theorem map_getD_range_length (l : List Nat) : (List.range l.length).map (l.getD · 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The entries of a list with its last two entries exchanged. -/
theorem getElem_take_append_swap {l : List Nat} (hl : 2 ≤ l.length) {m : Nat}
    (hm : m < (l.take (l.length - 2) ++ [l[l.length - 1], l[l.length - 2]]).length) :
    (l.take (l.length - 2) ++ [l[l.length - 1], l[l.length - 2]])[m] =
      if h : m < l.length - 2 then l[m] else if m = l.length - 2 then l[l.length - 1]
      else l[l.length - 2] := by
  rw [List.getElem_append]
  split
  · rename_i h
    have h' : m < l.length - 2 := by
      simpa [show min (l.length - 2) l.length = l.length - 2 by lia] using h
    simp [h']
  · rename_i h
    have h' : ¬ m < l.length - 2 := by
      simpa [show min (l.length - 2) l.length = l.length - 2 by lia] using h
    simp only [List.length_take, show min (l.length - 2) l.length = l.length - 2 by lia] at hm h ⊢
    by_cases h2 : m = l.length - 2
    · subst h2; simp
    · have : m - (l.length - 2) = 1 := by simp at hm; lia
      simp [h', h2, this]

/-- Exchanging the last two entries of a list keeps its length. -/
theorem length_take_append_swap {l : List Nat} (hl : 2 ≤ l.length) :
    (l.take (l.length - 2) ++ [l[l.length - 1], l[l.length - 2]]).length = l.length := by
  simp; lia

/-- Erasing `src < n` from `0, …, n - 1` removes the entry at position `src`. -/
theorem erase_range_eq_eraseIdx {n src : Nat} (hs : src < n) :
    (List.range n).erase src = (List.range n).eraseIdx src :=
  List.erase_eq_eraseIdx_of_idxOf (by
    have := List.nodup_range.idxOf_getElem (xs := List.range n) src (by simpa using hs)
    simpa using this)

/-- A list of numbers is its entries before position `d`, its entry `d`, and its entries after
`d`. -/
theorem eq_take_append_getD_cons_drop {d : Nat} {j : List Nat} (hj : d < j.length) :
    j = j.take d ++ j.getD d 0 :: j.drop (d + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    ← List.drop_eq_getElem_cons hj, List.take_append_drop]

/-- The entries of a list of numbers from position `d` on are its entry `d` followed by its entries
after `d`. -/
theorem drop_eq_getD_cons {d : Nat} {j : List Nat} (hj : d < j.length) :
    j.drop d = j.getD d 0 :: j.drop (d + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.drop_eq_getElem_cons hj

/-- The first `d + 1` entries of a list of numbers are its first `d` entries followed by its entry
`d`. -/
theorem take_succ_eq_append_getD {d : Nat} {j : List Nat} (hj : d < j.length) :
    j.take (d + 1) = j.take d ++ [j.getD d 0] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.take_succ_eq_append_getElem hj

/-- The first `d + 1` entries of `L ++ x :: R`, with `L` of length `d`, are `L ++ [x]`. -/
theorem take_succ_append_cons : ∀ {L R : List Nat} {x d : Nat}, L.length = d →
    (L ++ x :: R).take (d + 1) = L ++ [x]
  | [], _, _, _, h => by subst h; rfl
  | y :: L, R, x, d, h => by
    subst h
    rw [List.cons_append, List.length_cons, List.take_succ_cons,
      take_succ_append_cons (L := L) (R := R) rfl]
    rfl

/-- The entries of `L ++ x :: R` after position `d = L.length` are `R`. -/
theorem drop_succ_append_cons : ∀ {L R : List Nat} {x d : Nat}, L.length = d →
    (L ++ x :: R).drop (d + 1) = R
  | [], _, _, _, h => by subst h; rfl
  | y :: L, R, x, d, h => by
    subst h
    rw [List.cons_append, List.length_cons, List.drop_succ_cons,
      drop_succ_append_cons (L := L) (R := R) rfl]

/-- The entry at position `d = L.length` of `L ++ x :: R` is `x`. -/
theorem getD_append_cons {L R : List Nat} {x d : Nat} (h : L.length = d) :
    (L ++ x :: R).getD d 0 = x := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- In `j.take (d + 1) ++ R`, with `d < j.length`, the first `d` entries are those of `j`, the entry
`d` is that of `j`, and the entries after `d` are `R`. -/
theorem take_getD_drop_take_succ_append {j R : List Nat} {d : Nat} (hj : d < j.length) :
    (j.take (d + 1) ++ R).take d = j.take d ∧ (j.take (d + 1) ++ R).getD d 0 = j.getD d 0 ∧
      (j.take (d + 1) ++ R).drop (d + 1) = R := by
  rw [take_succ_eq_append_getD hj, List.append_assoc, List.singleton_append]
  have hl : (j.take d).length = d := by simp; lia
  refine ⟨?_, getD_append_cons hl, drop_succ_append_cons hl⟩
  rw [List.take_append_of_le_length (by lia), List.take_of_length_le (by lia)]

/-- Sorting a list sorted for `r` with a stable sort for the total preorder `c`: in the result, `p`
comes before `q` when `c p q`, and, if also `c q p`, when `r p q`. -/
theorem pairwise_mergeSort_of_pairwise {β : Type v} {c : β → β → Bool}
    (trans : ∀ a b d, c a b → c b d → c a d) (total : ∀ a b, c a b || c b a)
    {r : β → β → Prop} {l : List β} (hr : l.Pairwise r) :
    (l.mergeSort c).Pairwise fun p q => c p q ∧ (c q p → r p q) := by
  rw [← List.mergeSort_zipIdx, List.pairwise_map]
  have hs := List.pairwise_mergeSort (List.zipIdxLE_trans trans) (List.zipIdxLE_total total)
    l.zipIdx
  have hd : (l.zipIdx.mergeSort (List.zipIdxLE c)).Pairwise fun a b => a.2 ≠ b.2 := by
    have h := ((List.mergeSort_perm l.zipIdx (List.zipIdxLE c)).map (·.2)).nodup_iff.2
      (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
    exact List.pairwise_map.1 h
  refine (hs.and hd).imp_of_mem fun {a b} ha hb hab => ?_
  rcases a with ⟨x, i⟩
  rcases b with ⟨y, j⟩
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' (List.mem_mergeSort.1 ha)
  obtain ⟨hj, hy⟩ := List.mem_zipIdx' (List.mem_mergeSort.1 hb)
  obtain ⟨hab, hne⟩ := hab
  simp only [List.zipIdxLE, hx, hy] at hab hne ⊢
  cases hxy : c l[i] l[j] <;> cases hyx : c l[j] l[i] <;> simp_all
  exact List.pairwise_iff_getElem.1 hr i j hi hj (by lia)

/-- When `f` succeeds on every entry of `order`, the entry `i` of `order.filterMap f` is `f` of the
entry `i` of `order`. -/
theorem apply_getD_eq_some_getElem_filterMap {f : Nat → Option α} :
    ∀ {order : List Nat}, (∀ p ∈ order, (f p).isSome) →
    ∀ i (hi : i < (order.filterMap f).length), f (order.getD i 0) = some (order.filterMap f)[i]
  | [], _, i, hi => by simp at hi
  | p :: ps, h, i, hi => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h p List.mem_cons_self)
    have h' : ∀ p ∈ ps, (f p).isSome := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have e : (p :: ps).filterMap f = x :: ps.filterMap f := by simp [hx]
    rw [List.getElem_of_eq e]
    cases i with
    | zero => simpa using hx
    | succ i => simpa using apply_getD_eq_some_getElem_filterMap h' i (by simpa [e] using hi)

/-- `xs.foldl min init` is at most `init` and the entries of `xs`, and is one of them. -/
theorem foldl_min_le_and_mem (xs : List Nat) : ∀ init : Nat, xs.foldl min init ≤ init ∧
    (∀ x ∈ xs, xs.foldl min init ≤ x) ∧ (xs.foldl min init = init ∨ xs.foldl min init ∈ xs) := by
  induction xs with
  | nil => intro init; simp
  | cons y ys ih =>
    intro init
    obtain ⟨h1, h2, h3⟩ := ih (min init y)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨by lia, ⟨by lia, h2⟩, ?_⟩
    rcases h3 with h | h
    · rw [h]
      rcases Nat.le_total init y with h' | h'
      · left; lia
      · right; left; lia
    · right; right; exact h

/-- `xs.foldl max init` is at least `init` and the entries of `xs`, and is one of them. -/
theorem le_foldl_max_and_mem (xs : List Nat) : ∀ init : Nat, init ≤ xs.foldl max init ∧
    (∀ x ∈ xs, x ≤ xs.foldl max init) ∧ (xs.foldl max init = init ∨ xs.foldl max init ∈ xs) := by
  induction xs with
  | nil => intro init; simp
  | cons y ys ih =>
    intro init
    obtain ⟨h1, h2, h3⟩ := ih (max init y)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨by lia, ⟨by lia, h2⟩, ?_⟩
    rcases h3 with h | h
    · rw [h]
      rcases Nat.le_total init y with h' | h'
      · right; left; lia
      · left; lia
    · right; right; exact h

/-- Folding with `&&` from `b` tests whether `b` and all the entries are true. -/
theorem foldl_and_eq_and_all (l : List Bool) (b : Bool) :
    l.foldl (· && ·) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih, Bool.and_assoc]

/-- Folding with `||` from `b` tests whether `b` or some entry is true. -/
theorem foldl_or_eq_or_any (l : List Bool) (b : Bool) : l.foldl (· || ·) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih, Bool.or_assoc]

/-- When `q` holds exactly on the first `r` entries, it holds on `r` entries. -/
theorem countP_eq_of_forall_lt_of_forall_ge {xs : List α} {q : α → Bool} {r : Nat}
    (hr : r ≤ xs.length) (h1 : ∀ k (hk : k < xs.length), k < r → q xs[k])
    (h2 : ∀ k (hk : k < xs.length), r ≤ k → q xs[k] = false) :
    xs.countP q = r := by
  rw [← List.take_append_drop r xs, List.countP_append, List.countP_eq_length.2,
    List.countP_eq_zero.2]
  · simp; lia
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_drop]
    simp only [List.length_drop] at hk
    simp [h2 (r + k) (by lia) (by lia)]
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_take]
    simp only [List.length_take] at hk
    exact h1 k (by lia) (by lia)

/-- Counting with a fold from `n` adds the number of entries for which `p` holds. -/
theorem foldl_ite_add_one_eq_add_countP {β : Type u} (p : β → Bool) (l : List β) (n : Nat) :
    l.foldl (fun c x => if p x then c + 1 else c) n = n + l.countP p := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, List.countP_cons]
    split <;> lia

/-- Writing `x` at the last position of `L ++ [a]` gives `L ++ [x]`. -/
theorem set_append_singleton_of_eq_length {γ : Type v} {L : List γ} {i : Nat} (h : i = L.length)
    (a x : γ) : (L ++ [a]).set i x = L ++ [x] := by
  subst h
  induction L with
  | nil => rfl
  | cons y L ih => simp [ih]

/-- The list of `g (r - 1 - j)` for `j < r` is `M` when `g` reads `M` backwards. -/
theorem ofFn_sub_one_sub_eq {γ : Type v} (M : List γ) (r : Nat) (hr : r = M.length) (g : Nat → γ)
    (hg : ∀ i (hi : i < r), g i = M.reverse[i]'(by simp; lia)) :
    List.ofFn (fun j : Fin r => g (r - 1 - j)) = M := by
  apply List.ext_getElem (by simp [hr])
  intro j h1 h2
  simp only [List.getElem_ofFn]
  rw [hg _ (by simp at h1; lia), List.getElem_reverse]
  congr 1
  simp at h1; lia

/-- Sorting the entries with their positions by the entries, then dropping the positions, sorts
the entries. -/
theorem map_fst_mergeSort_zipIdx (le : α → α → Bool) (l : List α) :
    (l.zipIdx.mergeSort fun p q => le p.1 q.1).map (·.1) = l.mergeSort le := by
  rw [List.map_mergeSort (s := le) (fun _ _ _ _ => rfl), List.zipIdx_map_fst]

/-- Two entries of a list, in order, form a sublist. -/
theorem pair_getElem_sublist {β : Type v} (l : List β) {p q : Nat} (hpq : p < q)
    (hq : q < l.length) : [l[p], l[q]].Sublist l := by
  have hp : l[p] ∈ l.take q := List.mem_take_iff_getElem.2 ⟨p, by grind, rfl⟩
  have h2 : [l[q]].Sublist (l.drop q) := by
    rw [List.drop_eq_getElem_cons hq]; exact (List.nil_sublist _).cons_cons _
  have := (List.singleton_sublist.2 hp).append h2
  simpa [List.take_append_drop] using this

/-- `List.mergeSort` splits a list of at least two entries after its first `(n + 1) / 2` entries. -/
theorem mergeSort_eq_merge_take_drop {α : Type u} (le : α → α → Bool) (l : List α) :
    l.mergeSort le = List.merge ((l.take ((l.length + 1) / 2)).mergeSort le)
      ((l.drop ((l.length + 1) / 2)).mergeSort le) le := by
  conv => lhs; rw [← List.take_append_drop ((l.length + 1) / 2) l]
  exact List.mergeSort_append _ _ (by simp; lia) (by simp; lia)

/-- `List.mergeSort` of three entries, by cases on their comparisons: the counterpart of core's
`List.mergeSort_pair`. -/
theorem mergeSort_triple {α : Type u} (le : α → α → Bool) (x y z : α) : [x, y, z].mergeSort le =
    if le x y then (if le x z then (if le y z then [x, y, z] else [x, z, y]) else [z, x, y])
    else (if le y z then (if le x z then [y, x, z] else [y, z, x]) else [z, y, x]) := by
  rw [show [x, y, z] = [x, y] ++ [z] from rfl, List.mergeSort_append _ _ (by simp) (by simp),
    List.mergeSort_pair, List.mergeSort_singleton]
  cases hxy : le x y <;> cases hxz : le x z <;> cases hyz : le y z <;> simp [hxz, hyz]

/-- `List.merge xs ys le`, by structural recursion on `n`, which must be at least
`xs.length + ys.length` (`mergeFuel_eq_merge`). The kernel evaluates it, while core's `List.merge`
recurses by well-founded recursion, which the kernel does not reduce. -/
def mergeFuel (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeFuel le n xs (y :: ys) else y :: mergeFuel le n (x :: xs) ys

theorem mergeFuel_eq_merge (le : α → α → Bool) : ∀ (n : Nat) (xs ys : List α),
    xs.length + ys.length ≤ n → mergeFuel le n xs ys = xs.merge ys le
  | 0, xs, ys, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by lia)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by lia)
    subst hx hy
    simp [mergeFuel]
  | _ + 1, [], ys, _ => by simp [mergeFuel]
  | _ + 1, x :: xs, [], _ => by simp [mergeFuel]
  | n + 1, x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    rw [mergeFuel, List.cons_merge_cons]
    split
    · rw [mergeFuel_eq_merge le n xs (y :: ys) (by simp only [List.length_cons]; lia)]
    · rw [mergeFuel_eq_merge le n (x :: xs) ys (by simp only [List.length_cons]; lia)]

/-- `List.mergeSort l le`, by structural recursion on `n`, which must be at least `l.length`
(`mergeSortFuel_eq_mergeSort`): the same splits, after the first `(l.length + 1) / 2` entries, and
the same merges. The kernel evaluates it, while core's `List.mergeSort` recurses by well-founded
recursion, which the kernel does not reduce. -/
def mergeSortFuel (le : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | n + 1, l =>
    if l.length < 2 then l
    else
      mergeFuel le l.length (mergeSortFuel le n (l.take ((l.length + 1) / 2)))
        (mergeSortFuel le n (l.drop ((l.length + 1) / 2)))

theorem mergeSortFuel_eq_mergeSort (le : α → α → Bool) : ∀ (n : Nat) (l : List α),
    l.length ≤ n → mergeSortFuel le n l = l.mergeSort le
  | 0, l, h => by
    rw [List.eq_nil_of_length_eq_zero (by lia : l.length = 0)]
    simp [mergeSortFuel]
  | n + 1, l, h => by
    rw [mergeSortFuel]
    split
    · rename_i hl
      rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
      · simp
      · simp
      · simp only [List.length_cons] at hl
        lia
    · rename_i hl
      rw [mergeSortFuel_eq_mergeSort le n _ (by simp; lia),
        mergeSortFuel_eq_mergeSort le n _ (by simp; lia),
        mergeFuel_eq_merge le _ _ _ (by simp; lia), ← mergeSort_eq_merge_take_drop]

/-- `List.filterMap` depends only on the values of the function on the entries of the list: the
counterpart of core's `List.map_congr_left`. -/
theorem filterMap_congr_left {α : Type u} {β : Type v} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Merging after a prefix of the first run that comes before the head `y` of the second run. -/
theorem merge_append_cons_of_forall_le {le : α → α → Bool} {P Q ys : List α} {y : α}
    (h : ∀ x ∈ P, le x y = true) :
    List.merge (P ++ Q) (y :: ys) le = P ++ List.merge Q (y :: ys) le := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [List.cons_append, List.cons_merge_cons_pos _ _ _ (h x List.mem_cons_self),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

/-- The entry at position `axis ≤ i.length` of `i.insertIdx axis x` is `x`. -/
theorem getD_insertIdx_self {i : List Nat} {axis : Nat} (x : Nat) (h : axis ≤ i.length) :
    (i.insertIdx axis x).getD axis 0 = x := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [List.length_insertIdx, h]; lia)]
  simp

/-- A fold with a function that returns one of its arguments returns an element of the list. -/
theorem foldl_mem_cons_of_eq_or_eq (f : α → α → α) (hf : ∀ a b, f a b = a ∨ f a b = b) (x : α)
    (xs : List α) : xs.foldl f x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    have := ih (f x y)
    simp only [List.mem_cons] at this ⊢
    rcases hf x y with h | h <;> rw [h] at this ⊢ <;> rcases this with h' | h' <;> simp [h']

/-- Writing `x` at a position `k < l.length` puts it between the first `k` entries and the entries
after `k`. -/
theorem set_eq_take_append_singleton_append_drop {l : List Nat} {k : Nat} (hk : k < l.length)
    (x : Nat) : l.set k x = l.take k ++ [x] ++ l.drop (k + 1) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hk]

/-- The `k` entries of `l` from position `s` on (fewer at the end of `l`), as a list of entries
given by their positions. -/
theorem take_drop_eq_ofFn {β : Type v} (l : List β) (s k : Nat) :
    (l.drop s).take k =
      List.ofFn (fun j : Fin (min k (l.length - s)) => l[s + j.val]'(by have := j.isLt; lia)) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- The pairs of entries of two lists of the same length all satisfy `g` when `g` holds at every
position. -/
theorem all_zip_eq_true_iff {δ : Type u} {ε : Type v} (l : List δ) (l' : List ε)
    (h : l.length = l'.length) (g : δ × ε → Bool) :
    (l.zip l').all g = true ↔ ∀ k (hk : k < l.length), g (l[k], l'[k]'(h ▸ hk)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro H k hk
    exact H _ (List.mem_iff_getElem.2 ⟨k, by simp [h] at hk ⊢; lia, List.getElem_zip ..⟩)
  · intro H p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip] at hk
    rw [List.getElem_zip]
    exact H k (by lia)

/-- For a total preorder, `mergeSort` reverses a list whose entries strictly decrease: no two of
its entries compare both ways, so its only sorted permutation is its reverse. -/
theorem mergeSort_eq_reverse {le : α → α → Bool}
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) {l : List α}
    (h : l.Pairwise fun a b => le a b = false) : l.mergeSort le = l.reverse := by
  have hrefl : ∀ a, le a a = true := fun a => by simpa using total a a
  refine Perm.eq_of_pairwise (le := fun a b => le a b = true) ?_ (pairwise_mergeSort trans total l)
    ?_ ((mergeSort_perm l le).trans (reverse_perm l).symm)
  · intro a b ha hb hab hba
    rw [mem_mergeSort] at ha
    rw [mem_reverse] at hb
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem hb
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · have := pairwise_iff_getElem.1 h i j hi hj hij
      simp_all
    · rfl
    · have := pairwise_iff_getElem.1 h j i hj hi hij
      simp_all
  · rw [pairwise_reverse]
    refine h.imp fun {a b} hab => ?_
    have := total a b
    simp_all

end List
