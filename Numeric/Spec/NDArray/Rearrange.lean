/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Rearrange
public import Numeric.Spec.NDArray.Sort
import all Numeric.NDArray.Rearrange
import all Numeric.NDArray.Basic
import all Init.Data.List.Sort.Basic
import Numeric.Spec.NDArray.Creation
import Numeric.Spec.NDArray.Index

/-!
# Properties of `Numeric.NDArray.Rearrange`

* `lexsort`: `isSome_lexsort?_iff` (when it succeeds), `shape_lexsort?`, `toList_lexsort?` (its
  entries are `lexsortOrder`), `perm_lexsort?` (a permutation of the positions),
  `pairwise_lexLe_lexsort?` (the positions are sorted lexicographically by the keys, the last key
  first: `LexLe`, `lexRel_append_singleton`), `sublist_lexsort?` (stable: positions at which all the
  keys are equivalent keep their order), `pairwise_lexsort?` and `toList_lexsort?_eq_of_pairwise`
  (the result is the only permutation of the positions sorted for `LexBefore`, the lexicographic
  order refined by the positions). The order theorems hold for a `LawfulSortOrder`. `lexsortOrder`
  is one stable sort by each key in turn (`lexsortOrder_eq_foldl`).
* `getElem_resize`: the entry of `resize` at `j` is the entry of `a`, in row-major order, at the
  position of `j` modulo the number of entries of `a`.
* `trim_zeros`: `isSome_trimZeros?_iff` (when it succeeds), `trimZeros?_of_ndim_eq_zero`,
  `shape_trimZeros?` and `getElem_trimZeros?` (the slice `start:stop` of `a` along each axis, of
  bounds `trimBounds`). The bounds: `trimBounds_fst_of_front` (trimming the front, the slice starts at
  the smallest coordinate of a nonzero entry), `trimBounds_snd_of_back` (trimming the back, it stops
  after the largest one), `trimBounds_of_not_front_back` (otherwise the whole axis),
  `trimBounds_mem_of_nonzero` (only zeros are trimmed) and `trimBounds_of_forall_zero`,
  `shape_trimZeros?_of_forall_zero` (all zeros: empty along every axis, as NumPy). `nonzeroBox_spec`
  characterizes the box of the nonzero entries.
-/

public section

universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- Reading a list at each of its positions gives the list. -/
theorem map_getD_range (l : List Nat) : (List.range l.length).map (l.getD · 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

omit [Storage α] in
/-- One step of `lexsortOrder` permutes the positions. -/
theorem lexsortStep_perm [SortOrder α] (k : Array α) (order : List Nat) (hk : ∀ p ∈ order, p < k.size) :
    ((argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map fun r => order.getD r 0).Perm
      order := by
  have hl : (order.filterMap fun p => k[p]?).length = order.length := by
    rw [List.length_filterMap_eq_countP, List.countP_eq_length]
    intro p hp
    simp [hk p hp]
  have h := (argsortList_perm SortOrder.le (order.filterMap fun p => k[p]?)).map
    fun r => order.getD r 0
  rw [hl, map_getD_range] at h
  exact h

omit [Storage α] in
/-- `lexsortOrder` is a permutation of the positions, when every key has an entry at each
position. -/
theorem lexsortOrder_perm [SortOrder α] (n : Nat) (keys : List (Array α))
    (hk : ∀ k ∈ keys, k.size = n) : (lexsortOrder n keys).Perm (List.range n) := by
  unfold lexsortOrder
  suffices h : ∀ (order : List Nat), order.Perm (List.range n) →
      (keys.foldl (fun order k => (argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map
        fun r => order.getD r 0) order).Perm (List.range n) from h _ (List.Perm.refl _)
  induction keys with
  | nil => intro order h; exact h
  | cons k ks ih =>
    intro order h
    simp only [List.foldl_cons]
    apply ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
    refine (lexsortStep_perm k order fun p hp => ?_).trans h
    have := (h.mem_iff).1 hp
    rw [hk k List.mem_cons_self]
    simpa using this

/-! ### The order of `lexsort` -/

/-- The comparison of the positions `p` and `q` by the entries of the key `k` for `le`. Positions
out of range come last (they do not occur in `lexsort`). -/
@[expose] def keyLe (le : α → α → Bool) (k : Array α) (p q : Nat) : Bool :=
  match k[p]?, k[q]? with
  | some x, some y => le x y
  | _, none => true
  | none, some _ => false

omit [Storage α] in
/-- On positions of the key, `keyLe` compares its entries. -/
theorem keyLe_of_lt (le : α → α → Bool) (k : Array α) {p q : Nat} (hp : p < k.size) (hq : q < k.size) :
    keyLe le k p q = le k[p] k[q] := by
  simp [keyLe, hp, hq]

/-- The lexicographic comparison of positions by the keys `keys`, the last key first, refined by `r₀`
where all the keys are equivalent (`lexRel_append_singleton`). -/
@[expose] def lexRel (le : α → α → Bool) (keys : List (Array α)) (r₀ : Nat → Nat → Prop) :
    Nat → Nat → Prop :=
  keys.foldl (fun r k p q => keyLe le k p q ∧ (keyLe le k q p → r p q)) r₀

/-- Position `p` comes before position `q` in the order of `lexsort` by `keys`: the last key decides;
where its entries at `p` and `q` are equivalent, the previous key decides, and so on; where all the
keys are equivalent, the smaller position comes first. -/
@[expose] def LexBefore (le : α → α → Bool) (keys : List (Array α)) (p q : Nat) : Prop :=
  lexRel le keys (· < ·) p q

/-- The entries of the keys at position `p` are lexicographically at most those at position `q`, the
last key first. -/
@[expose] def LexLe (le : α → α → Bool) (keys : List (Array α)) (p q : Nat) : Prop :=
  lexRel le keys (fun _ _ => True) p q

omit [Storage α] in
/-- Without keys, `lexRel` is the refinement `r₀`. -/
@[simp] theorem lexRel_nil (le : α → α → Bool) (r₀ : Nat → Nat → Prop) : lexRel le [] r₀ = r₀ := rfl

omit [Storage α] in
/-- The last key decides first; the other keys decide where its entries are equivalent. -/
theorem lexRel_append_singleton (le : α → α → Bool) (keys : List (Array α)) (k : Array α)
    (r₀ : Nat → Nat → Prop) (p q : Nat) :
    lexRel le (keys ++ [k]) r₀ p q ↔ keyLe le k p q ∧ (keyLe le k q p → lexRel le keys r₀ p q) := by
  simp [lexRel, List.foldl_append]

omit [Storage α] in
/-- `lexRel` is monotone in the refinement `r₀`. -/
theorem lexRel_mono (le : α → α → Bool) (keys : List (Array α)) {r₀ r₁ : Nat → Nat → Prop}
    (h : ∀ p q, r₀ p q → r₁ p q) {p q : Nat} (hpq : lexRel le keys r₀ p q) : lexRel le keys r₁ p q := by
  induction keys generalizing r₀ r₁ with
  | nil => exact h p q hpq
  | cons k ks ih =>
    exact ih (r₀ := fun p q => keyLe le k p q ∧ (keyLe le k q p → r₀ p q))
      (fun p q hr => ⟨hr.1, fun h' => h p q (hr.2 h')⟩) hpq

omit [Storage α] in
/-- Where all the keys are equivalent, `lexRel` is `r₀`. -/
theorem lexRel_iff_of_equiv (le : α → α → Bool) (keys : List (Array α)) {r₀ : Nat → Nat → Prop}
    {p q : Nat} (h : ∀ k ∈ keys, keyLe le k p q ∧ keyLe le k q p) : lexRel le keys r₀ p q ↔ r₀ p q := by
  induction keys generalizing r₀ with
  | nil => rfl
  | cons k ks ih =>
    rw [lexRel, List.foldl_cons, ← lexRel, ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))]
    have := h k List.mem_cons_self
    simp [this.1, this.2]

omit [Storage α] in
/-- `lexRel` is asymmetric when `r₀` is. -/
theorem lexRel_asymm (le : α → α → Bool) (keys : List (Array α)) {r₀ : Nat → Nat → Prop}
    (h : ∀ p q, r₀ p q → r₀ q p → False) {p q : Nat} (hpq : lexRel le keys r₀ p q)
    (hqp : lexRel le keys r₀ q p) : False := by
  induction keys generalizing r₀ with
  | nil => exact h p q hpq hqp
  | cons k ks ih =>
    exact ih (r₀ := fun p q => keyLe le k p q ∧ (keyLe le k q p → r₀ p q))
      (fun p q h1 h2 => h p q (h1.2 h2.1) (h2.2 h1.1)) hpq hqp

omit [Storage α] in
/-- `keyLe` is transitive for a lawful sort order. -/
theorem keyLe_trans [SortOrder α] [LawfulSortOrder α] (k : Array α) (a b c : Nat)
    (hab : keyLe SortOrder.le k a b) (hbc : keyLe SortOrder.le k b c) : keyLe SortOrder.le k a c := by
  unfold keyLe at *
  cases ha : k[a]? <;> cases hb : k[b]? <;> cases hc : k[c]? <;> simp_all
  exact LawfulSortOrder.le_trans _ _ _ hab hbc

omit [Storage α] in
/-- `keyLe` is total for a lawful sort order. -/
theorem keyLe_total [SortOrder α] [LawfulSortOrder α] (k : Array α) (a b : Nat) :
    keyLe SortOrder.le k a b || keyLe SortOrder.le k b a := by
  unfold keyLe
  cases ha : k[a]? <;> cases hb : k[b]? <;> simp
  simpa using LawfulSortOrder.le_total (α := α) _ _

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

omit [Storage α] in
/-- When `f` succeeds on every entry of `order`, the entry `i` of `order.filterMap f` is `f` of the
entry `i` of `order`. -/
theorem getD_filterMap {f : Nat → Option α} : ∀ {order : List Nat}, (∀ p ∈ order, (f p).isSome) →
    ∀ i (hi : i < (order.filterMap f).length), f (order.getD i 0) = some (order.filterMap f)[i]
  | [], _, i, hi => by simp at hi
  | p :: ps, h, i, hi => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h p List.mem_cons_self)
    have h' : ∀ p ∈ ps, (f p).isSome := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have e : (p :: ps).filterMap f = x :: ps.filterMap f := by simp [hx]
    rw [List.getElem_of_eq e]
    cases i with
    | zero => simpa using hx
    | succ i => simpa using getD_filterMap h' i (by simpa [e] using hi)

omit [Storage α] in
/-- One step of `lexsortOrder` is a stable sort of the positions by the entries of the key. -/
theorem lexsortStep_eq [SortOrder α] (k : Array α) (order : List Nat)
    (hk : ∀ p ∈ order, p < k.size) :
    (argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map (fun r => order.getD r 0) =
      order.mergeSort (keyLe SortOrder.le k) := by
  have hs : ∀ p ∈ order, (k[p]?).isSome := fun p hp => by simp [hk p hp]
  have hl : (order.filterMap fun p => k[p]?).length = order.length := by
    rw [List.length_filterMap_eq_countP, List.countP_eq_length]
    intro p hp
    simp [hk p hp]
  unfold argsortList
  rw [List.map_map, List.map_mergeSort (s := keyLe SortOrder.le k)]
  · congr 1
    rw [← List.map_map, List.zipIdx_map_snd, hl, ← List.range_eq_range']
    exact map_getD_range order
  · intro a ha b hb
    rcases a with ⟨x, i⟩
    rcases b with ⟨y, j⟩
    obtain ⟨hi, hx⟩ := List.mem_zipIdx' ha
    obtain ⟨hj, hy⟩ := List.mem_zipIdx' hb
    have h1 := getD_filterMap hs i hi
    have h2 := getD_filterMap hs j hj
    simp only [List.getD_eq_getElem?_getD] at h1 h2
    simp [keyLe, hx, hy, h1, h2]

omit [Storage α] in
/-- `lexsortOrder` sorts the positions stably by each key in turn, from the first to the last. -/
theorem lexsortOrder_eq_foldl [SortOrder α] (n : Nat) (keys : List (Array α))
    (hk : ∀ k ∈ keys, k.size = n) :
    lexsortOrder n keys =
      keys.foldl (fun order k => order.mergeSort (keyLe SortOrder.le k)) (List.range n) := by
  unfold lexsortOrder
  suffices h : ∀ order : List Nat, (∀ p ∈ order, p < n) →
      keys.foldl (fun order k => (argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map
        fun r => order.getD r 0) order =
      keys.foldl (fun order k => order.mergeSort (keyLe SortOrder.le k)) order from
    h _ fun p hp => by simpa using hp
  induction keys with
  | nil => intro order _; rfl
  | cons k ks ih =>
    intro order ho
    simp only [List.foldl_cons]
    rw [lexsortStep_eq k order fun p hp => by rw [hk k List.mem_cons_self]; exact ho p hp]
    exact ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) _
      fun p hp => ho p (List.mem_mergeSort.1 hp)

omit [Storage α] in
/-- Sorting stably by each key in turn, from a list sorted for `r`, sorts for `lexRel` refined by
`r`. -/
theorem pairwise_foldl_mergeSort [SortOrder α] [LawfulSortOrder α] (keys : List (Array α)) :
    ∀ (order : List Nat) (r : Nat → Nat → Prop), order.Pairwise r →
      (keys.foldl (fun order k => order.mergeSort (keyLe SortOrder.le k)) order).Pairwise
        (lexRel SortOrder.le keys r) := by
  induction keys with
  | nil => intro order r h; exact h
  | cons k ks ih =>
    intro order r h
    exact ih _ _ (pairwise_mergeSort_of_pairwise (keyLe_trans k) (keyLe_total k) h)

omit [Storage α] in
/-- `lexsortOrder` sorts the positions for `LexBefore`: by the last key, then by the previous keys
where the later ones are equivalent, then by position. -/
theorem pairwise_lexsortOrder [SortOrder α] [LawfulSortOrder α] (n : Nat) (keys : List (Array α))
    (hk : ∀ k ∈ keys, k.size = n) : (lexsortOrder n keys).Pairwise (LexBefore SortOrder.le keys) := by
  rw [lexsortOrder_eq_foldl n keys hk]
  exact pairwise_foldl_mergeSort keys _ _ List.pairwise_lt_range

omit [Storage α] in
/-- `lexsortOrder` sorts the positions lexicographically by the keys, the last key first. -/
theorem pairwise_lexLe_lexsortOrder [SortOrder α] [LawfulSortOrder α] (n : Nat)
    (keys : List (Array α)) (hk : ∀ k ∈ keys, k.size = n) :
    (lexsortOrder n keys).Pairwise (LexLe SortOrder.le keys) :=
  (pairwise_lexsortOrder n keys hk).imp fun h => lexRel_mono _ _ (fun _ _ _ => trivial) h

omit [Storage α] in
/-- `lexsortOrder` is stable: positions `p < q` at which all the keys are equivalent keep their order.
-/
theorem sublist_lexsortOrder [SortOrder α] [LawfulSortOrder α] (n : Nat) (keys : List (Array α))
    (hk : ∀ k ∈ keys, k.size = n) {p q : Nat} (hpq : p < q) (hq : q < n)
    (h : ∀ k ∈ keys, keyLe SortOrder.le k p q ∧ keyLe SortOrder.le k q p) :
    [p, q].Sublist (lexsortOrder n keys) := by
  have hperm := lexsortOrder_perm n keys hk
  have hs := pairwise_lexsortOrder n keys hk
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 (hperm.mem_iff.2 (List.mem_range.2 (by lia : p < n)))
  obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 (hperm.mem_iff.2 (List.mem_range.2 hq))
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · have := pair_sublist _ hij hj
    rwa [hpi, hqj] at this
  · lia
  · have := List.pairwise_iff_getElem.1 hs j i hj hi hji
    rw [hpi, hqj, LexBefore, lexRel_iff_of_equiv _ _ fun k hk' => (h k hk').symm] at this
    lia

omit [Storage α] in
/-- `lexsortOrder` is the only permutation of the positions sorted for `LexBefore`. -/
theorem eq_lexsortOrder_of_pairwise [SortOrder α] [LawfulSortOrder α] (n : Nat)
    (keys : List (Array α)) (hk : ∀ k ∈ keys, k.size = n) {l : List Nat}
    (hl : l.Perm (List.range n)) (hs : l.Pairwise (LexBefore SortOrder.le keys)) :
    l = lexsortOrder n keys :=
  List.Perm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 => (lexRel_asymm _ _ (fun _ _ h h' => by lia) h1 h2).elim) hs
    (pairwise_lexsortOrder n keys hk) (hl.trans (lexsortOrder_perm n keys hk).symm)

/-- `lexsort?` of valid keys is the order `lexsortOrder`. -/
theorem lexsort?_eq [SortOrder α] (k : NDArray α) (ks : List (NDArray α))
    (h : (k :: ks).all (fun x => x.ndim == 1 && x.shape == k.shape) = true) :
    lexsort? (k :: ks) = some (ofArray [(lexsortOrder (k.shape.getD 0 0)
      ((k :: ks).map (·.toArray))).length] (lexsortOrder (k.shape.getD 0 0)
        ((k :: ks).map (·.toArray))).toArray (by simp)) := by
  unfold lexsort?
  simp only [h, ↓reduceIte]

/-- `lexsort?` succeeds exactly when there is a key and all the keys have the same shape `[n]`. -/
theorem isSome_lexsort?_iff [SortOrder α] (keys : List (NDArray α)) :
    (lexsort? keys).isSome ↔ keys ≠ [] ∧ ∃ n, ∀ x ∈ keys, x.shape = [n] := by
  cases keys with
  | nil => simp [lexsort?]
  | cons k ks =>
    unfold lexsort?
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split
    · rename_i h
      simp only [Option.isSome_some, true_iff]
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨n, hn⟩ := List.length_eq_one_iff.1 (h k List.mem_cons_self).1
      exact ⟨n, fun x hx => (h x hx).2.trans hn⟩
    · rename_i h
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
      intro n hn
      apply h
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
      intro x hx
      refine ⟨by simp [ndim, hn x hx], (hn x hx).trans (hn k List.mem_cons_self).symm⟩

/-- `lexsort?` of keys of shape `[n]` is the 1-dimensional array of the positions `lexsortOrder`. -/
theorem lexsort?_eq_some [SortOrder α] {keys : List (NDArray α)} {n : Nat} (hne : keys ≠ [])
    (hs : ∀ x ∈ keys, x.shape = [n]) :
    lexsort? keys = some (ofList1 (lexsortOrder n (keys.map (·.toArray)))) := by
  cases keys with
  | nil => exact absurd rfl hne
  | cons k ks =>
    have h : (k :: ks).all (fun x => x.ndim == 1 && x.shape == k.shape) = true := by
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
      intro x hx
      exact ⟨by simp [ndim, hs x hx], (hs x hx).trans (hs k List.mem_cons_self).symm⟩
    have e : k.shape.getD 0 0 = n := by simp [hs k List.mem_cons_self]
    rw [lexsort?_eq k ks h]
    simp only [e]
    rfl

/-- When `lexsort?` succeeds, its entries are `lexsortOrder n` of the keys, which all have `n`
entries. -/
theorem toList_lexsort? [SortOrder α] {keys : List (NDArray α)} {r : NDArray Nat}
    (h : lexsort? keys = some r) : ∃ n, (∀ k ∈ keys.map (·.toArray), k.size = n) ∧
      r.toList = lexsortOrder n (keys.map (·.toArray)) ∧ r.toList.length = n := by
  obtain ⟨hne, n, hs⟩ := (isSome_lexsort?_iff keys).1 (by simp [h])
  rw [lexsort?_eq_some hne hs] at h
  cases h
  have hk : ∀ k ∈ keys.map (·.toArray), k.size = n := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
    simp [hs y hy]
  refine ⟨n, hk, by simp [ofList1, ofArray1, toList], ?_⟩
  simp [ofList1, ofArray1, toList, (lexsortOrder_perm n _ hk).length_eq]

/-- The result of `lexsort?` has the shape of the keys. -/
theorem shape_lexsort? [SortOrder α] {keys : List (NDArray α)} {r : NDArray Nat}
    (h : lexsort? keys = some r) {x : NDArray α} (hx : x ∈ keys) : r.shape = x.shape := by
  obtain ⟨hne, n, hs⟩ := (isSome_lexsort?_iff keys).1 (by simp [h])
  rw [lexsort?_eq_some hne hs] at h
  cases h
  have hk : ∀ k ∈ keys.map (·.toArray), k.size = n := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
    simp [hs y hy]
  rw [hs x hx]
  simp [ofList1, ofArray1, (lexsortOrder_perm n _ hk).length_eq]

/-- The entries of `lexsort?` are a permutation of the positions of the keys. -/
theorem perm_lexsort? [SortOrder α] {keys : List (NDArray α)} {r : NDArray Nat}
    (h : lexsort? keys = some r) : r.toList.Perm (List.range r.toList.length) := by
  obtain ⟨n, hk, e, hl⟩ := toList_lexsort? h
  rw [hl, e]
  exact lexsortOrder_perm _ _ hk

/-- `lexsort?` sorts the positions lexicographically by the keys, the last key first: the keys at
an earlier position of the result are lexicographically at most those at a later one. -/
theorem pairwise_lexLe_lexsort? [SortOrder α] [LawfulSortOrder α] {keys : List (NDArray α)}
    {r : NDArray Nat} (h : lexsort? keys = some r) :
    r.toList.Pairwise (LexLe SortOrder.le (keys.map (·.toArray))) := by
  obtain ⟨n, hk, e, -⟩ := toList_lexsort? h
  rw [e]
  exact pairwise_lexLe_lexsortOrder _ _ hk

/-- `lexsort?` sorts the positions for `LexBefore`: by the keys, the last key first, then by
position. With `perm_lexsort?`, this determines the result (`toList_lexsort?_eq_of_pairwise`). -/
theorem pairwise_lexsort? [SortOrder α] [LawfulSortOrder α] {keys : List (NDArray α)}
    {r : NDArray Nat} (h : lexsort? keys = some r) :
    r.toList.Pairwise (LexBefore SortOrder.le (keys.map (·.toArray))) := by
  obtain ⟨n, hk, e, -⟩ := toList_lexsort? h
  rw [e]
  exact pairwise_lexsortOrder _ _ hk

/-- `lexsort?` is stable: positions `p < q` at which all the keys are equivalent keep their order. -/
theorem sublist_lexsort? [SortOrder α] [LawfulSortOrder α] {keys : List (NDArray α)}
    {r : NDArray Nat} (h : lexsort? keys = some r) {p q : Nat} (hpq : p < q)
    (hq : q < r.toList.length)
    (heq : ∀ k ∈ keys.map (·.toArray), keyLe SortOrder.le k p q ∧ keyLe SortOrder.le k q p) :
    [p, q].Sublist r.toList := by
  obtain ⟨n, hk, e, hl⟩ := toList_lexsort? h
  rw [hl] at hq
  rw [e]
  exact sublist_lexsortOrder _ _ hk hpq hq heq

/-- The result of `lexsort?` is the only permutation of the positions sorted for `LexBefore`. -/
theorem toList_lexsort?_eq_of_pairwise [SortOrder α] [LawfulSortOrder α]
    {keys : List (NDArray α)} {r : NDArray Nat} (h : lexsort? keys = some r) {l : List Nat}
    (hl : l.Perm (List.range r.toList.length))
    (hs : l.Pairwise (LexBefore SortOrder.le (keys.map (·.toArray)))) : r.toList = l := by
  obtain ⟨n, hk, e, hn⟩ := toList_lexsort? h
  rw [hn] at hl
  rw [e]
  exact (eq_lexsortOrder_of_pairwise _ _ hk hl hs).symm

/-- On a 1-dimensional key, `keyLe` compares its entries. -/
theorem keyLe_toArray (le : α → α → Bool) {x : NDArray α} {n : Nat} (hx : x.shape = [n]) {p q : Nat}
    (hp : p < n) (hq : q < n) :
    keyLe le x.toArray p q = le (x[[p]]'(by rw [hx]; exact ⟨hp, trivial⟩))
      (x[[q]]'(by rw [hx]; exact ⟨hq, trivial⟩)) := by
  rw [keyLe_of_lt le _ (by simp [hx, hp]) (by simp [hx, hq]), getElem_toArray_of_shape_eq hx,
    getElem_toArray_of_shape_eq hx]

/-- `resize` has the requested shape. -/
@[simp] theorem shape_resize [Zero α] (a : NDArray α) (s : Shape) : (a.resize s).shape = s := by
  unfold resize
  split <;> rfl

/-- The entries of `resize` repeat those of `a` in row-major order. -/
theorem getElem_resize [Zero α] (a : NDArray α) (s : Shape) (h0 : a.shape.size ≠ 0) (j : List Nat)
    (hj : InBounds j (a.resize s).shape) :
    (a.resize s)[j] = a.toArray[flatIndex s j % a.shape.size]'(by
      rw [size_toArray]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0)) := by
  have e : a.resize s = ofArray s (Array.ofFn fun k : Fin s.size =>
      a.toArray[k.1 % a.shape.size]'(by
        rw [size_toArray]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0))) (by simp) := by
    simp [resize, h0]
  rw [getElem_of_eq e, getElem_ofArray]
  simp

/-- `resize` of an empty array is zeros. -/
theorem resize_of_empty [Zero α] (a : NDArray α) (s : Shape) (h0 : a.shape.size = 0) :
    a.resize s = full s 0 := by
  simp [resize, h0]

/-! ### `trim_zeros` -/

/-- `xs.foldl min init` is at most `init` and the entries of `xs`, and is one of them. -/
theorem foldl_min_spec (xs : List Nat) : ∀ init : Nat, xs.foldl min init ≤ init ∧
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
theorem foldl_max_spec (xs : List Nat) : ∀ init : Nat, init ≤ xs.foldl max init ∧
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

variable [Truthy α]

/-- `nonzeroBox` is `none` exactly when all the entries are zero. -/
theorem nonzeroBox_eq_none_iff (a : NDArray α) :
    a.nonzeroBox = none ↔ ∀ i (h : InBounds i a.shape), Truthy.isNonzero a[i] = false := by
  unfold nonzeroBox
  simp only
  split
  · rename_i h
    simp only [true_iff]
    intro i hi
    cases hp : Truthy.isNonzero a[i]
    · rfl
    · have := (mem_nonzeroIndicesBy _ a).2 ⟨hi, hp⟩
      rw [List.isEmpty_iff] at h
      rw [h] at this
      simp at this
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro hall
    apply h
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    intro i hi
    obtain ⟨hb, hp⟩ := (mem_nonzeroIndicesBy _ a).1 hi
    simp [hall i hb] at hp

/-- The box of the nonzero entries: along each axis `d`, `box[d] = (lo, hi)`, where `lo` and `hi`
are the smallest and the largest coordinates along `d` of the nonzero entries. -/
theorem nonzeroBox_spec {a : NDArray α} {box : List (Nat × Nat)} (h : a.nonzeroBox = some box) :
    box.length = a.ndim ∧ ∀ d (hd : d < box.length),
      (∀ i (hi : InBounds i a.shape), Truthy.isNonzero a[i] = true →
        box[d].1 ≤ i.getD d 0 ∧ i.getD d 0 ≤ box[d].2) ∧
      (∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true ∧ i.getD d 0 = box[d].1) ∧
      (∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true ∧ i.getD d 0 = box[d].2) := by
  unfold nonzeroBox at h
  simp only at h
  have hmem : ∀ i, i ∈ nonzeroIndicesBy Truthy.isNonzero a ↔
      ∃ h : InBounds i a.shape, Truthy.isNonzero a[i] = true := fun i => mem_nonzeroIndicesBy _ a
  generalize nonzeroIndicesBy Truthy.isNonzero a = idx at h hmem
  split at h
  · cases h
  · rename_i hne
    cases h
    refine ⟨by simp, fun d hd => ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    obtain ⟨i0, rest, rfl⟩ : ∃ i0 rest, idx = i0 :: rest := by
      cases idx with
      | nil => simp at hne
      | cons i0 rest => exact ⟨i0, rest, rfl⟩
    obtain ⟨hb0, hp0⟩ := (hmem i0).1 List.mem_cons_self
    simp only [List.headD_cons]
    generalize hxs : (i0 :: rest).map (·.getD d 0) = xs
    have hx0 : i0.getD d 0 ∈ xs := by rw [← hxs]; exact List.mem_map_of_mem List.mem_cons_self
    obtain ⟨-, hmin, hmin'⟩ := foldl_min_spec xs (i0.getD d 0)
    obtain ⟨-, hmax, hmax'⟩ := foldl_max_spec xs 0
    have hof : ∀ x ∈ xs, ∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true ∧
        i.getD d 0 = x := by
      intro x hx
      rw [← hxs] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hb, hp⟩ := (hmem i).1 hi
      exact ⟨i, hb, hp, rfl⟩
    refine ⟨fun i hi hp => ?_, ?_, ?_⟩
    · have hx : i.getD d 0 ∈ xs := by
        rw [← hxs]; exact List.mem_map_of_mem ((hmem i).2 ⟨hi, hp⟩)
      exact ⟨hmin _ hx, hmax _ hx⟩
    · rcases hmin' with h | h
      · exact ⟨i0, hb0, hp0, h.symm⟩
      · exact hof _ h
    · rcases hmax' with h | h
      · have := hmax _ hx0
        exact ⟨i0, hb0, hp0, by lia⟩
      · exact hof _ h

/-- The bounds `(start, stop)`, along each axis, of the slice that `trimZeros?` keeps, when it trims
the front (`front`) and the back (`back`): if `a` has a nonzero entry, `start` is the smallest
coordinate along the axis of a nonzero entry (`0` without `front`), and `stop` is one more than the
largest one (the length of the axis without `back`); if all the entries are zero, `(0, 0)` on every
axis (`trimBounds_fst_of_front`, `trimBounds_snd_of_back`, `trimBounds_of_forall_zero`). -/
@[expose] def trimBounds (a : NDArray α) (front back : Bool) : List (Nat × Nat) :=
  match a.nonzeroBox with
  | none => a.shape.map fun _ => (0, 0)
  | some box => (box.zip a.shape).map fun x =>
    (if front then x.1.1 else 0, if back then x.1.2 + 1 else x.2)

/-- `trimBounds` has one pair of bounds per axis. -/
@[simp] theorem length_trimBounds (a : NDArray α) (front back : Bool) :
    (trimBounds a front back).length = a.ndim := by
  unfold trimBounds
  split
  · simp [ndim]
  · rename_i box h
    simp [(nonzeroBox_spec h).1, ndim]

/-- The bounds of `trimBounds` from the box of the nonzero entries. -/
theorem getElem_trimBounds_of_some {a : NDArray α} {box : List (Nat × Nat)}
    (h : a.nonzeroBox = some box) (front back : Bool) (d : Nat)
    (hd : d < (trimBounds a front back).length) :
    (trimBounds a front back)[d] =
      (if front then (box[d]'(by simpa [(nonzeroBox_spec h).1] using hd)).1 else 0,
        if back then (box[d]'(by simpa [(nonzeroBox_spec h).1] using hd)).2 + 1
        else a.shape[d]'(by simpa [ndim] using hd)) := by
  simp only [trimBounds, h, List.getElem_map, List.getElem_zip]

/-- If all the entries are zero, `trimZeros?` keeps the empty slice `0:0` along every axis. -/
theorem trimBounds_of_forall_zero {a : NDArray α}
    (h : ∀ i (hi : InBounds i a.shape), Truthy.isNonzero a[i] = false) (front back : Bool) :
    trimBounds a front back = a.shape.map fun _ => (0, 0) := by
  simp [trimBounds, (nonzeroBox_eq_none_iff a).2 h]

/-- When trimming the front of an array with a nonzero entry, the slice along each axis starts at
the smallest coordinate along it of a nonzero entry. -/
theorem trimBounds_fst_of_front {a : NDArray α} (back : Bool) (d : Nat)
    (hd : d < (trimBounds a true back).length)
    (hnz : ∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true) :
    (∀ i (hi : InBounds i a.shape), Truthy.isNonzero a[i] = true →
      (trimBounds a true back)[d].1 ≤ i.getD d 0) ∧
    ∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true ∧
      i.getD d 0 = (trimBounds a true back)[d].1 := by
  obtain ⟨box, h⟩ : ∃ box, a.nonzeroBox = some box := by
    cases hb : a.nonzeroBox with
    | none =>
      obtain ⟨i, hi, hp⟩ := hnz
      simp [(nonzeroBox_eq_none_iff a).1 hb i hi] at hp
    | some box => exact ⟨box, rfl⟩
  have hd' : d < box.length := by simpa [(nonzeroBox_spec h).1] using hd
  obtain ⟨h1, h2, -⟩ := (nonzeroBox_spec h).2 d hd'
  simp only [getElem_trimBounds_of_some h, ↓reduceIte]
  exact ⟨fun i hi hp => (h1 i hi hp).1, h2⟩

/-- When trimming the back of an array with a nonzero entry, the slice along each axis stops after
the largest coordinate along it of a nonzero entry. -/
theorem trimBounds_snd_of_back {a : NDArray α} (front : Bool) (d : Nat)
    (hd : d < (trimBounds a front true).length)
    (hnz : ∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true) :
    (∀ i (hi : InBounds i a.shape), Truthy.isNonzero a[i] = true →
      i.getD d 0 < (trimBounds a front true)[d].2) ∧
    ∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true ∧
      i.getD d 0 + 1 = (trimBounds a front true)[d].2 := by
  obtain ⟨box, h⟩ : ∃ box, a.nonzeroBox = some box := by
    cases hb : a.nonzeroBox with
    | none =>
      obtain ⟨i, hi, hp⟩ := hnz
      simp [(nonzeroBox_eq_none_iff a).1 hb i hi] at hp
    | some box => exact ⟨box, rfl⟩
  have hd' : d < box.length := by simpa [(nonzeroBox_spec h).1] using hd
  obtain ⟨h1, -, ⟨i, hi, hp, he⟩⟩ := (nonzeroBox_spec h).2 d hd'
  simp only [getElem_trimBounds_of_some h, ↓reduceIte]
  exact ⟨fun i hi hp => by have := (h1 i hi hp).2; lia, i, hi, hp, by rw [he]⟩

/-- Without trimming the front of an array with a nonzero entry, the slice starts at `0`; without
trimming the back, it stops at the end of the axis. -/
theorem trimBounds_of_not_front_back {a : NDArray α} (front back : Bool) (d : Nat)
    (hd : d < (trimBounds a front back).length)
    (hnz : ∃ i, ∃ hi : InBounds i a.shape, Truthy.isNonzero a[i] = true) :
    (front = false → (trimBounds a front back)[d].1 = 0) ∧
    (back = false → (trimBounds a front back)[d].2 = a.shape[d]'(by simpa [ndim] using hd)) := by
  obtain ⟨box, h⟩ : ∃ box, a.nonzeroBox = some box := by
    cases hb : a.nonzeroBox with
    | none =>
      obtain ⟨i, hi, hp⟩ := hnz
      simp [(nonzeroBox_eq_none_iff a).1 hb i hi] at hp
    | some box => exact ⟨box, rfl⟩
  simp only [getElem_trimBounds_of_some h]
  constructor
  · rintro rfl; rfl
  · rintro rfl; rfl

/-- The slice of `trimZeros?` contains every nonzero entry: only zeros are trimmed. -/
theorem trimBounds_mem_of_nonzero {a : NDArray α} (front back : Bool) (d : Nat)
    (hd : d < (trimBounds a front back).length) {i : List Nat} (hi : InBounds i a.shape)
    (hp : Truthy.isNonzero a[i] = true) :
    (trimBounds a front back)[d].1 ≤ i.getD d 0 ∧ i.getD d 0 < (trimBounds a front back)[d].2 := by
  obtain ⟨box, h⟩ : ∃ box, a.nonzeroBox = some box := by
    cases hb : a.nonzeroBox with
    | none => simp [(nonzeroBox_eq_none_iff a).1 hb i hi] at hp
    | some box => exact ⟨box, rfl⟩
  have hd' : d < box.length := by simpa [(nonzeroBox_spec h).1] using hd
  obtain ⟨h1, -, -⟩ := (nonzeroBox_spec h).2 d hd'
  have hlt : i.getD d 0 < a.shape[d]'(by simpa [ndim] using hd) := by
    have hl := hi.length_eq
    have hdi : d < i.length := by simp [ndim] at hd; lia
    have := hi.getElem_lt d hdi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi] using this
  have := h1 i hi hp
  simp only [getElem_trimBounds_of_some h]
  cases front <;> cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> lia

/-- The bounds of `trimBounds` lie inside the axes. -/
theorem trimBounds_le (a : NDArray α) (front back : Bool) (d : Nat)
    (hd : d < (trimBounds a front back).length) :
    (trimBounds a front back)[d].1 ≤ a.shape[d]'(by simpa [ndim] using hd) ∧
      (trimBounds a front back)[d].2 ≤ a.shape[d]'(by simpa [ndim] using hd) := by
  cases hb : a.nonzeroBox with
  | none => simp [trimBounds, hb]
  | some box =>
    have hd' : d < box.length := by simpa [(nonzeroBox_spec hb).1] using hd
    obtain ⟨h1, ⟨i, hi, hp, he⟩, ⟨i', hi', hp', he'⟩⟩ := (nonzeroBox_spec hb).2 d hd'
    have hlt : ∀ i, InBounds i a.shape → i.getD d 0 < a.shape[d]'(by simpa [ndim] using hd) := by
      intro i hi
      have hl := hi.length_eq
      have hdi : d < i.length := by simp [ndim] at hd; lia
      have := hi.getElem_lt d hdi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi] using this
    have := hlt i hi
    have := hlt i' hi'
    simp only [getElem_trimBounds_of_some hb]
    constructor
    · cases front <;> simp <;> lia
    · cases back <;> simp <;> lia

omit [Truthy α] in
/-- The slices `start:stop` with step `1` of the bounds `b` select the box of `b`. -/
theorem valid_map_range : ∀ (b : List (Nat × Nat)) (s : Shape), b.length = s.length →
    (∀ d (h1 : d < b.length) (h2 : d < s.length), b[d].1 ≤ b[d].2 ∧ b[d].2 ≤ s[d]) →
    AxisSel.Valid (b.map fun p => .range p.1 1 (p.2 - p.1)) s
  | [], [], _, _ => trivial
  | p :: b, n :: s, hl, h => by
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine ⟨fun k hk => by lia, valid_map_range b s (by simpa using hl) fun d h1 h2 => ?_⟩
    have := h (d + 1) (by simpa using h1) (by simpa using h2)
    simp only [List.getElem_cons_succ] at this
    exact this
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

omit [Truthy α] in
/-- The shape selected by ranges of step `1`: their lengths. -/
@[simp] theorem outShape_map_range (b : List (Nat × Nat)) :
    AxisSel.outShape (b.map fun p => .range p.1 1 (p.2 - p.1)) = b.map fun p => p.2 - p.1 := by
  induction b with
  | nil => rfl
  | cons p b ih => simp [AxisSel.outShape, ih]

omit [Truthy α] in
/-- Ranges of step `1` select the entry at `j + start`. -/
theorem source_map_range : ∀ (b : List (Nat × Nat)) (j : List Nat), j.length = b.length →
    AxisSel.source (b.map fun p => .range p.1 1 (p.2 - p.1)) j =
      List.zipWith (· + ·) j (b.map (·.1))
  | [], [], _ => rfl
  | p :: b, k :: j, hl => by
    simp only [List.map_cons, AxisSel.source, List.zipWith_cons_cons]
    rw [source_map_range b j (by simpa using hl)]
    congr 1
    lia
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

omit [Truthy α] in
/-- Clamping a bound inside the axis leaves it unchanged. -/
theorem clampBound_natCast {n k : Nat} (hk : k ≤ n) : Slice.clampBound n 0 n (k : Int) = k := by
  have : ¬ ((k : Int) < 0) := by lia
  simp only [Slice.clampBound, this, ↓reduceIte]
  lia

omit [Truthy α] in
/-- The slice of `trimZeros?` along an axis of length `n`, with the nonzero entries between `lo` and
`hi`. -/
theorem normalize_trimSlice {n lo hi : Nat} (front back : Bool) (hlo : lo ≤ n) (hhi : hi + 1 ≤ n) :
    ({ start := if front then some (lo : Int) else none,
       stop := if back then some ((hi : Int) + 1) else none } : Slice).normalize n =
      some (((if front then lo else 0 : Nat) : Int), 1,
        (if back then hi + 1 else n) - (if front then lo else 0)) := by
  have c1 := clampBound_natCast hlo
  have c2 := clampBound_natCast hhi
  simp only [Int.natCast_add, Int.cast_ofNat_Int] at c2
  cases front <;> cases back <;> simp [Slice.normalize, c1, c2] <;> split <;> lia

omit [Truthy α] in
/-- The slice `0:0` selects no position. -/
theorem normalize_emptySlice (n : Nat) :
    ({ start := some 0, stop := some 0 } : Slice).normalize n = some (((0 : Nat) : Int), 1, 0 - 0) := by
  simp [Slice.normalize, Slice.clampBound]
  lia

omit [Truthy α] in
/-- Slices with step `1` resolve to ranges. -/
theorem resolveItems_slices : ∀ (s : Shape) (sls : List Slice) (b : List (Nat × Nat)),
    sls.length = s.length → b.length = s.length →
    (∀ d (h1 : d < sls.length) (h2 : d < s.length) (h3 : d < b.length),
      sls[d].normalize s[d] = some ((b[d].1 : Int), 1, b[d].2 - b[d].1)) →
    resolveItems (sls.map .slice) s = .ok (b.map fun p => .range p.1 1 (p.2 - p.1))
  | [], [], [], _, _, _ => by simp [resolveItems]
  | n :: s, sl :: sls, p :: b, h1, h2, h => by
    have h0 := h 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.map_cons, resolveItems, h0]
    rw [resolveItems_slices s sls b (by simpa using h1) (by simpa using h2) fun d h1 h2 h3 => by
      have := h (d + 1) (by simpa using h1) (by simpa using h2) (by simpa using h3)
      simp only [List.getElem_cons_succ] at this
      exact this]
    rfl
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, h2, _ => by simp at h2
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

omit [Truthy α] in
/-- A basic index made of slices with step `1` resolves to ranges. -/
theorem resolveIndex_slices {s : Shape} {sls : List Slice} {b : List (Nat × Nat)}
    (h1 : sls.length = s.length) (h2 : b.length = s.length)
    (h : ∀ d (h1 : d < sls.length) (h2 : d < s.length) (h3 : d < b.length),
      sls[d].normalize s[d] = some ((b[d].1 : Int), 1, b[d].2 - b[d].1)) :
    resolveIndex (sls.map .slice) s = .ok (b.map fun p => .range p.1 1 (p.2 - p.1)) := by
  have hc : (sls.map IndexItem.slice).count .ellipsis = 0 := by simp [List.count_eq_zero]
  have he : expandEllipsis (sls.map .slice) s.length = .ok (sls.map .slice) := by
    simp only [expandEllipsis, hc]
  simp only [resolveIndex, he, bind, Except.bind]
  exact resolveItems_slices s sls b h1 h2 h

/-- The slice of `trimZeros?` lies inside `a`. -/
theorem valid_trimBounds (a : NDArray α) (front back : Bool) :
    AxisSel.Valid ((trimBounds a front back).map fun p => .range p.1 1 (p.2 - p.1)) a.shape := by
  refine valid_map_range _ _ (by simp [ndim]) fun d h1 h2 => ⟨?_, (trimBounds_le a front back d h1).2⟩
  cases hb : a.nonzeroBox with
  | none => simp [trimBounds, hb]
  | some box =>
    have hd' : d < box.length := by simpa [(nonzeroBox_spec hb).1] using h1
    obtain ⟨-, ⟨i, hi, hp, he⟩, ⟨i', hi', -, he'⟩⟩ := (nonzeroBox_spec hb).2 d hd'
    have hlo : box[d].1 ≤ box[d].2 := by
      obtain ⟨h1', -, -⟩ := (nonzeroBox_spec hb).2 d hd'
      have := h1' i hi hp
      lia
    have hlt : i'.getD d 0 < a.shape[d] := by
      have hl := hi'.length_eq
      have hdi : d < i'.length := by lia
      have := hi'.getElem_lt d hdi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi] using this
    simp only [getElem_trimBounds_of_some hb]
    cases front <;> cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> lia

/-- Whether `trimZeros?` trims the front: when `trim` contains `f`, in any case. -/
@[expose] def trimFront (trim : String) : Bool := trim.toLower.contains 'f'

/-- Whether `trimZeros?` trims the back: when `trim` contains `b`, in any case. -/
@[expose] def trimBack (trim : String) : Bool := trim.toLower.contains 'b'

/-- The slice of `trimZeros?` along an axis on which the nonzero entries lie between `x.1` and
`x.2`. -/
@[expose] def trimSlice (front back : Bool) (x : Nat × Nat) : Slice :=
  { start := if front then some (x.1 : Int) else none,
    stop := if back then some ((x.2 : Int) + 1) else none }

/-- `trimZeros?` of an array with at least one axis, for a valid `trim`, is the slice of `a` of
bounds `trimBounds` along each axis. -/
theorem trimZeros?_eq_index {a : NDArray α} {trim : String}
    (ht : trim.toLower ∈ ["fb", "bf", "f", "b"]) (hd : a.ndim ≠ 0) :
    a.trimZeros? trim = some (a.index ((trimBounds a (trimFront trim) (trimBack trim)).map
      fun p => .range p.1 1 (p.2 - p.1)) (valid_trimBounds a _ _)) := by
  have hv : (trim.toLower == "fb" || trim.toLower == "bf" || trim.toLower == "f" ||
      trim.toLower == "b") = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h <;> simp [h]
  unfold trimZeros?
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd]
  cases hb : a.nonzeroBox with
  | none =>
    have hr := resolveIndex_slices (s := a.shape)
      (sls := (List.range a.ndim).map fun _ => ({ start := some 0, stop := some 0 } : Slice))
      (b := trimBounds a (trimFront trim) (trimBack trim)) (by simp [ndim]) (by simp [ndim])
      fun d h1 h2 h3 => by
        simp only [List.getElem_map, trimBounds, hb]
        exact normalize_emptySlice _
    have key : ∀ items, items = ((List.range a.ndim).map
        fun _ => ({ start := some 0, stop := some 0 } : Slice)).map .slice →
        a.index? items = .ok (a.index ((trimBounds a (trimFront trim) (trimBack trim)).map
          fun p => .range p.1 1 (p.2 - p.1)) (valid_trimBounds a _ _)) := by
      rintro items rfl
      exact index?_eq hr
    rw [key _ ?h]
    case h => simp
  | some box =>
    have hl := (nonzeroBox_spec hb).1
    have hr := resolveIndex_slices (s := a.shape)
      (sls := box.map (trimSlice (trimFront trim) (trimBack trim)))
      (b := trimBounds a (trimFront trim) (trimBack trim)) (by simp [hl, ndim]) (by simp [ndim])
      fun d h1 h2 h3 => by
        have hd' : d < box.length := by simpa using h1
        have hle := trimBounds_le a (trimFront trim) (trimBack trim) d h3
        simp only [getElem_trimBounds_of_some hb] at hle ⊢
        simp only [List.getElem_map, trimSlice]
        have hlo : box[d].1 ≤ a.shape[d] := by
          cases hf : trimFront trim
          · obtain ⟨-, ⟨i, hi, -, he⟩, -⟩ := (nonzeroBox_spec hb).2 d hd'
            have hl := hi.length_eq
            have hdi : d < i.length := by lia
            have := hi.getElem_lt d hdi
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi] at he
            rw [← he]; exact Nat.le_of_lt this
          · simpa [hf] using hle.1
        have hhi : box[d].2 + 1 ≤ a.shape[d] := by
          cases hbk : trimBack trim
          · obtain ⟨-, -, ⟨i, hi, -, he⟩⟩ := (nonzeroBox_spec hb).2 d hd'
            have hl := hi.length_eq
            have hdi : d < i.length := by lia
            have := hi.getElem_lt d hdi
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi] at he
            rw [← he]; exact this
          · simpa [hbk] using hle.2
        rw [normalize_trimSlice _ _ hlo hhi]
    have key : ∀ items, items = (box.map (trimSlice (trimFront trim) (trimBack trim))).map .slice →
        a.index? items = .ok (a.index ((trimBounds a (trimFront trim) (trimBack trim)).map
          fun p => .range p.1 1 (p.2 - p.1)) (valid_trimBounds a _ _)) := by
      rintro items rfl
      exact index?_eq hr
    rw [key _ ?h]
    case h =>
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      rcases x with ⟨lo, hi⟩
      rfl

/-- `trimZeros?` fails for a value of `trim` other than `fb`, `bf`, `f` and `b`, in any case. -/
theorem trimZeros?_eq_none (a : NDArray α) {trim : String}
    (ht : trim.toLower ∉ ["fb", "bf", "f", "b"]) : a.trimZeros? trim = none := by
  have hv : (trim.toLower == "fb" || trim.toLower == "bf" || trim.toLower == "f" ||
      trim.toLower == "b") = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    simp [ht]
  unfold trimZeros?
  simp only [hv, Bool.not_false, ↓reduceIte]

/-- `trimZeros?` returns a 0-dimensional array unchanged. -/
theorem trimZeros?_of_ndim_eq_zero {a : NDArray α} {trim : String}
    (ht : trim.toLower ∈ ["fb", "bf", "f", "b"]) (hd : a.ndim = 0) : a.trimZeros? trim = some a := by
  have hv : (trim.toLower == "fb" || trim.toLower == "bf" || trim.toLower == "f" ||
      trim.toLower == "b") = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h <;> simp [h]
  unfold trimZeros?
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd]

/-- `trimZeros?` succeeds exactly for the values `fb`, `bf`, `f` and `b` of `trim`, in any case. -/
theorem isSome_trimZeros?_iff (a : NDArray α) (trim : String) :
    (a.trimZeros? trim).isSome ↔ trim.toLower ∈ ["fb", "bf", "f", "b"] := by
  by_cases ht : trim.toLower ∈ ["fb", "bf", "f", "b"]
  · simp only [ht, iff_true]
    by_cases hd : a.ndim = 0
    · simp [trimZeros?_of_ndim_eq_zero ht hd]
    · simp [trimZeros?_eq_index ht hd]
  · simp [ht, trimZeros?_eq_none a ht]

/-- When `trimZeros?` succeeds on an array with at least one axis, it is the slice of bounds
`trimBounds`. -/
theorem trimZeros?_spec {a : NDArray α} {trim : String} {r : NDArray α}
    (h : a.trimZeros? trim = some r) (hd : a.ndim ≠ 0) :
    r = a.index ((trimBounds a (trimFront trim) (trimBack trim)).map
      fun p => .range p.1 1 (p.2 - p.1)) (valid_trimBounds a _ _) := by
  by_cases ht : trim.toLower ∈ ["fb", "bf", "f", "b"]
  · rw [trimZeros?_eq_index ht hd] at h
    exact (Option.some.inj h).symm
  · rw [trimZeros?_eq_none a ht] at h
    cases h

/-- The shape of `trimZeros?` along each axis is the length `stop - start` of the slice it keeps
(`trimBounds`). -/
theorem shape_trimZeros? {a : NDArray α} {trim : String} {r : NDArray α}
    (h : a.trimZeros? trim = some r) (hd : a.ndim ≠ 0) :
    r.shape = (trimBounds a (trimFront trim) (trimBack trim)).map fun p => p.2 - p.1 := by
  rw [trimZeros?_spec h hd, shape_index, outShape_map_range]

/-- If all the entries are zero, `trimZeros?` is empty along every axis. -/
theorem shape_trimZeros?_of_forall_zero {a : NDArray α} {trim : String} {r : NDArray α}
    (h : a.trimZeros? trim = some r) (hd : a.ndim ≠ 0)
    (hz : ∀ i (hi : InBounds i a.shape), Truthy.isNonzero a[i] = false) :
    r.shape = a.shape.map fun _ => 0 := by
  rw [shape_trimZeros? h hd, trimBounds_of_forall_zero hz, List.map_map]
  rfl

/-- The entry of `trimZeros?` at `j` comes from the multi-index `j + start` of `a`. -/
theorem inBounds_trimZeros? {a : NDArray α} {trim : String} {r : NDArray α}
    (h : a.trimZeros? trim = some r) (hd : a.ndim ≠ 0) {j : List Nat} (hj : InBounds j r.shape) :
    InBounds (List.zipWith (· + ·) j ((trimBounds a (trimFront trim) (trimBack trim)).map (·.1)))
      a.shape := by
  have e := trimZeros?_spec h hd
  subst e
  rw [shape_index] at hj
  have := AxisSel.inBounds_source (valid_trimBounds a (trimFront trim) (trimBack trim)) hj
  rwa [source_map_range _ _ (by simpa using hj.length_eq)] at this

/-- The entries of `trimZeros?` are those of `a` from the start of the slice (`trimBounds`): the entry
at `j` is the entry of `a` at `j + start`. -/
theorem getElem_trimZeros? {a : NDArray α} {trim : String} {r : NDArray α}
    (h : a.trimZeros? trim = some r) (hd : a.ndim ≠ 0) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = a[List.zipWith (· + ·) j ((trimBounds a (trimFront trim) (trimBack trim)).map (·.1))]'(
      inBounds_trimZeros? h hd hj) := by
  have e := trimZeros?_spec h hd
  subst e
  rw [getElem_index]
  have hj' := hj
  rw [shape_index] at hj'
  exact getElem_congr (source_map_range _ _ (by simpa using hj'.length_eq)) _

end NDArray

end Numeric
