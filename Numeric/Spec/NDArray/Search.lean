/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search
import all Numeric.NDArray.Search
public import Numeric.Spec.NDArray.Sort
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort

/-!
# Properties of `Numeric.NDArray.Search`

The theorems about the definitions of `Numeric.NDArray.Search`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Search`.

* `searchsorted`: `shape_searchsorted`, `isSome_searchsorted?_iff`, `searchsorted!_eq`; on a sorted
  `x1` (for a lawful sort order), `getElem_searchsorted` (the number of entries of `x1` below the
  value, or not above it if `right`) and `searchsorted_spec` (the insertion point: the entries
  before it are below the value, those after are not). The same for any transitive comparison:
  `searchsortedBy_eq_countP`, `searchsortedBy_spec`.
* `searchsorted` with a sorter: `isSome_searchsortedSorterBy?_iff`, `shape_searchsortedSorterBy?`,
  `getElem_searchsortedSorterBy?` (NumPy's binary search), `searchsortedSorterBy?_eq_countP`.
* `nonzero`: `isSome_nonzero?_iff`, `length_nonzero`, `getElem_nonzero` (the coordinates of the
  nonzero entries, `mem_nonzeroIndicesBy`, in row-major order, `pairwise_nonzeroIndicesBy`).
* `count_nonzero`: `isSome_countNonzero?_iff`, `countNonzero?_eq`, `countNonzero!_eq`,
  `shape_countNonzeroBy`, `getElem_countNonzeroBy` (the number of nonzero entries of each fiber).
-/

public section


universe u v

namespace Numeric

open Shape

/-! ### Bisection -/

section Bisect

variable {α : Type u}

/-- When `q` holds on a prefix of `xs`, `bisect` from `[lo, hi)` finds the end of the prefix in
`[lo, hi]`. -/
theorem bisect_spec {xs : Array α} {q : α → Bool} (hq : IsPrefixPred xs q) (lo hi : Nat)
    (hhi : hi ≤ xs.size) (hlo : lo ≤ hi) :
    lo ≤ bisect xs q lo hi hhi ∧ bisect xs q lo hi hhi ≤ hi ∧
      (∀ k (hk : k < xs.size), lo ≤ k → k < bisect xs q lo hi hhi → q xs[k]) ∧
      (∀ k (hk : k < xs.size), bisect xs q lo hi hhi ≤ k → k < hi → q xs[k] = false) := by
  induction lo, hi, hhi using bisect.induct xs q with
  | case1 lo hi hhi h hmid ih =>
    rw [bisect]; simp only [h, hmid, ↓reduceDIte, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := ih (by lia)
    refine ⟨by lia, h2, fun k hk hlok hkr => ?_, h4⟩
    by_cases hk' : k ≤ (lo + hi) / 2
    · exact hq k _ hk _ hk' hmid
    · exact h3 k hk (by lia) hkr
  | case2 lo hi hhi h hmid ih =>
    rw [bisect]; simp only [h, hmid, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := ih (by lia)
    refine ⟨h1, by lia, h3, fun k hk hrk hkh => ?_⟩
    by_cases hk' : k < (lo + hi) / 2
    · exact h4 k hk hrk hk'
    · cases hqk : q xs[k]
      · rfl
      · exact absurd (hq _ k _ hk (by lia) hqk) hmid
  | case3 lo hi hhi h =>
    rw [bisect]; simp only [h, ↓reduceDIte]
    exact ⟨Nat.le_refl _, hlo, fun k _ h1 h2 => by lia, fun k _ h1 h2 => by lia⟩

/-- When `q` holds exactly on the first `r` entries, it holds on `r` entries. -/
theorem countP_eq_of_prefix {xs : List α} {q : α → Bool} {r : Nat} (hr : r ≤ xs.length)
    (h1 : ∀ k (hk : k < xs.length), k < r → q xs[k]) (h2 : ∀ k (hk : k < xs.length), r ≤ k → q xs[k] = false) :
    xs.countP q = r := by
  rw [← List.take_append_drop r xs, List.countP_append, List.countP_eq_length.2, List.countP_eq_zero.2]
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

/-- When `q` holds on a prefix of `xs`, bisection finds the length of the prefix: the number of entries
for which `q` holds. -/
theorem bisect_eq_countP {xs : Array α} {q : α → Bool} (hq : IsPrefixPred xs q) :
    bisect xs q 0 xs.size (Nat.le_refl _) = xs.toList.countP q := by
  obtain ⟨-, h2, h3, h4⟩ := bisect_spec hq 0 xs.size (Nat.le_refl _) (Nat.zero_le _)
  refine (countP_eq_of_prefix (by simpa using h2) (fun k hk hkr => ?_) (fun k hk hrk => ?_)).symm
  · have := h3 k (by simpa using hk) (Nat.zero_le _) hkr
    simpa using this
  · have := h4 k (by simpa using hk) hrk (by simpa using hk)
    simpa using this

/-- On a list sorted for a transitive comparison `le`, the entries before which `v` goes (those below
it, or those not above it if `right`) form a prefix. -/
theorem isPrefixPred_of_sorted {xs : Array α} {le : α → α → Bool}
    (trans : ∀ a b c : α, le a b → le b c → le a c) (hs : xs.toList.Pairwise fun a b => le a b)
    (v : α) (right : Bool) :
    IsPrefixPred xs fun e => if right then le e v else !le v e := by
  intro i k hi hk hik hqk
  rcases Nat.lt_or_eq_of_le hik with hlt | rfl
  · have hle : le xs[i] xs[k] := by
      have := List.pairwise_iff_getElem.1 hs i k (by simpa using hi) (by simpa using hk) hlt
      simpa using this
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_eq_eq_not, Bool.not_true] at hqk ⊢
      cases hvi : le v xs[i]
      · rfl
      · exact absurd (trans _ _ _ hvi hle) (by simp [hqk])
    · simp only [↓reduceIte] at hqk ⊢
      exact trans _ _ _ hle hqk
  · exact hqk

end Bisect

/-! ### `searchsorted` -/

namespace NDArray

variable {α : Type u} [Storage α]

variable (le : α → α → Bool) (x1 x2 : NDArray α) (right : Bool)

/-- `searchsortedBy` has the shape of the searched values `x2`. -/
@[simp] theorem shape_searchsortedBy : (searchsortedBy le x1 x2 right).shape = x2.shape := by rfl

/-- `bisect` does not depend on the proof of its bound. -/
theorem bisect_congr {α : Type u} {xs : Array α} {q : α → Bool} {lo hi hi' : Nat} (h : hi = hi')
    (hh : hi ≤ xs.size) (hh' : hi' ≤ xs.size) : bisect xs q lo hi hh = bisect xs q lo hi' hh' := by
  subst h; rfl

/-- `bisectBuf` is `bisect` on the entries of the buffer. -/
theorem bisectBuf_eq {α : Type u} [Storage α] (b : Storage.Buf α) (q : α → Bool) (lo hi : Nat)
    (hhi : hi ≤ Storage.size b) :
    Storage.bisectBuf b q lo hi hhi =
      bisect (Storage.toArray b) q lo hi (by rw [← Storage.size_eq]; exact hhi) := by
  fun_induction Storage.bisectBuf b q lo hi hhi with
  | case1 lo hi hhi h hq ih => rw [bisect]; simp_all
  | case2 lo hi hhi h hq ih => rw [bisect]; simp_all
  | case3 lo hi hhi h => rw [bisect]; simp only [h, ↓reduceDIte]

/-- The entry of `searchsortedBy` at `j` is the bisection for `x2[j]` in the entries of `x1`. -/
theorem getElem_searchsortedBy (j : List Nat) (hj : InBounds j (searchsortedBy le x1 x2 right).shape) :
    (searchsortedBy le x1 x2 right)[j] =
      bisect x1.toArray (fun e => if right then le e x2[j] else !le x2[j] e) 0 x1.toArray.size
        (Nat.le_refl _) := by
  refine (getElem_map _ x2 j hj).trans ?_
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, bisectBuf_eq] <;>
    exact bisect_congr (Storage.size_eq x1.buf) _ _

/-- When the entries of `x1` are sorted for a transitive comparison `le`, the entry of
`searchsortedBy` at `j` is the number of entries of `x1` below `x2[j]` (those `e` with
`¬ le x2[j] e`), or not above it if `right` (those `e` with `le e x2[j]`). -/
theorem searchsortedBy_eq_countP (trans : ∀ a b c : α, le a b → le b c → le a c)
    (hs : x1.toList.Pairwise fun a b => le a b) (j : List Nat)
    (hj : InBounds j (searchsortedBy le x1 x2 right).shape) :
    (searchsortedBy le x1 x2 right)[j] =
      x1.toList.countP fun e => if right then le e x2[j] else !le x2[j] e := by
  rw [getElem_searchsortedBy, bisect_eq_countP (isPrefixPred_of_sorted trans hs _ right)]
  rfl

/-- `searchsortedBy` finds the insertion point: when the entries of `x1` are sorted for a transitive
comparison `le`, the entry `i` of the result at `j` is at most the number of entries of `x1`, the
entries of `x1` before position `i` go before `x2[j]` (they are below it: `¬ le x2[j] e`, or, if
`right`, not above it: `le e x2[j]`), and those from position `i` on do not. -/
theorem searchsortedBy_spec (trans : ∀ a b c : α, le a b → le b c → le a c)
    (hs : x1.toList.Pairwise fun a b => le a b) (j : List Nat)
    (hj : InBounds j (searchsortedBy le x1 x2 right).shape) :
    (searchsortedBy le x1 x2 right)[j] ≤ x1.toArray.size ∧
      (∀ k (hk : k < x1.toArray.size), k < (searchsortedBy le x1 x2 right)[j] →
        (if right then le x1.toArray[k] x2[j] else !le x2[j] x1.toArray[k]) = true) ∧
      (∀ k (hk : k < x1.toArray.size), (searchsortedBy le x1 x2 right)[j] ≤ k →
        (if right then le x1.toArray[k] x2[j] else !le x2[j] x1.toArray[k]) = false) := by
  rw [getElem_searchsortedBy]
  obtain ⟨-, h2, h3, h4⟩ := bisect_spec (isPrefixPred_of_sorted trans hs x2[j] right) 0
    x1.toArray.size (Nat.le_refl _) (Nat.zero_le _)
  exact ⟨h2, fun k hk hkr => h3 k hk (Nat.zero_le _) hkr, fun k hk hrk => h4 k hk hrk hk⟩

/-- `searchsorted?` succeeds when `x1` is 1-dimensional. -/
theorem searchsorted?_eq [SortOrder α] {x1 : NDArray α} (h : x1.ndim = 1) (x2 : NDArray α)
    (right : Bool) : searchsorted? x1 x2 right = some (searchsorted x1 x2 right) := by
  simp [searchsorted?, h]

/-- `searchsorted` is `searchsortedBy` for NumPy's ascending order (`SortOrder.le`). -/
theorem searchsorted_eq [SortOrder α] (x1 x2 : NDArray α) (right : Bool) :
    searchsorted x1 x2 right = searchsortedBy SortOrder.le x1 x2 right := by
  rfl

/-- `searchsorted` has the shape of the searched values `x2`. -/
@[simp] theorem shape_searchsorted [SortOrder α] (x1 x2 : NDArray α) (right : Bool) :
    (searchsorted x1 x2 right).shape = x2.shape := by
  rfl

/-- For a lawful sort order, when `x1` is sorted, the entry of `searchsorted` at `j` is the number
of entries of `x1` below `x2[j]` (`right = false`, NumPy's `side='left'`), or not above it
(`right = true`). -/
theorem getElem_searchsorted [SortOrder α] [LawfulSortOrder α] {x1 : NDArray α} (x2 : NDArray α)
    (right : Bool) (hs : x1.toList.Pairwise fun a b => SortOrder.le a b) (j : List Nat)
    (hj : InBounds j (searchsorted x1 x2 right).shape) :
    (searchsorted x1 x2 right)[j] = x1.toList.countP fun e =>
      if right then SortOrder.le e (x2[j]'(by simpa using hj))
      else !SortOrder.le (x2[j]'(by simpa using hj)) e := by
  rw [getElem_congr_coll (searchsorted_eq x1 x2 right)]
  exact searchsortedBy_eq_countP _ x1 x2 right LawfulSortOrder.le_trans hs j _

/-- For a lawful sort order, `searchsorted` in a sorted `x1` finds the insertion point of each
entry of `x2` (`searchsortedBy_spec`): the entries of `x1` before it are below the entry
(`right = false`), or not above it (`right = true`), and the others are not. -/
theorem searchsorted_spec [SortOrder α] [LawfulSortOrder α] {x1 : NDArray α} (x2 : NDArray α)
    (right : Bool) (hs : x1.toList.Pairwise fun a b => SortOrder.le a b) (j : List Nat)
    (hj : InBounds j (searchsorted x1 x2 right).shape) :
    (searchsorted x1 x2 right)[j] ≤ x1.toArray.size ∧
      (∀ k (hk : k < x1.toArray.size), k < (searchsorted x1 x2 right)[j] →
        (if right then SortOrder.le x1.toArray[k] (x2[j]'(by simpa using hj))
          else !SortOrder.le (x2[j]'(by simpa using hj)) x1.toArray[k]) = true) ∧
      (∀ k (hk : k < x1.toArray.size), (searchsorted x1 x2 right)[j] ≤ k →
        (if right then SortOrder.le x1.toArray[k] (x2[j]'(by simpa using hj))
          else !SortOrder.le (x2[j]'(by simpa using hj)) x1.toArray[k]) = false) := by
  rw [getElem_congr_coll (searchsorted_eq x1 x2 right)]
  exact searchsortedBy_spec _ x1 x2 right LawfulSortOrder.le_trans hs j _

/-- `searchsorted?` succeeds exactly when `x1` is 1-dimensional. -/
theorem isSome_searchsorted?_iff [SortOrder α] (x1 x2 : NDArray α) (right : Bool) :
    (searchsorted? x1 x2 right).isSome ↔ x1.ndim = 1 := by
  by_cases h : x1.ndim = 1 <;> simp [searchsorted?, h]

/-- `searchsorted!` is `searchsorted` when `x1` is 1-dimensional. -/
theorem searchsorted!_eq [SortOrder α] {x1 : NDArray α} (h : x1.ndim = 1) (x2 : NDArray α)
    (right : Bool) : searchsorted! x1 x2 right = searchsorted x1 x2 right := by
  unfold searchsorted!
  rw [searchsorted?_eq h]
  rfl

end NDArray

/-! ### NumPy's binary search, and `searchsorted` with a sorter -/

section NumPySearch

variable {α : Type u}

/-- When every position it reads can be read, `searchLoop?` succeeds with `searchLoop`. -/
theorem searchLoop?_eq_some (get : Nat → Option α) (g : Nat → α) (q : α → Bool) (len : Nat) :
    ∀ (base : Nat), 1 ≤ len → (∀ i < base + len, get i = some (g i)) →
      searchLoop? get q base len = some (searchLoop g q base len) := by
  induction len using Nat.strongRecOn with
  | _ len ih =>
    intro base hlen hget
    rw [searchLoop?, searchLoop]
    split
    · rw [hget base (by lia)]
      rfl
    · rw [hget (base + len / 2) (by lia)]
      simp only
      split
      · exact ih (len - len / 2) (by lia) _ (by lia) fun i hi => hget i (by lia)
      · exact ih (len - len / 2) (by lia) _ (by lia) fun i hi => hget i (by lia)

/-- The invariant of NumPy's binary search on entries `g 0, …, g (n - 1)` on which `q` holds on a
prefix: the insertion position stays in `[base, base + len]`. The result is the length of the
prefix. -/
theorem searchLoop_spec (g : Nat → α) (q : α → Bool) (n : Nat)
    (hq : ∀ i k, i ≤ k → k < n → q (g k) → q (g i)) (len : Nat) :
    ∀ (base : Nat), 1 ≤ len → base + len ≤ n → (∀ i < base, q (g i)) →
      (∀ i, base + len ≤ i → i < n → q (g i) = false) →
      searchLoop g q base len ≤ n ∧ (∀ i < searchLoop g q base len, q (g i)) ∧
        (∀ i, searchLoop g q base len ≤ i → i < n → q (g i) = false) := by
  induction len using Nat.strongRecOn with
  | _ len ih =>
    intro base hlen hbl hlo hhi
    rw [searchLoop]
    split
    · have hl : len = 1 := by lia
      subst hl
      split
      · rename_i hb
        refine ⟨by lia, fun i hi => ?_, fun i hi hin => hhi i (by lia) hin⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact hlo i hi
        · exact hb
      · rename_i hb
        refine ⟨by lia, hlo, fun i hi hin => ?_⟩
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact hhi i (by lia) hin
        · simpa using hb
    · rename_i hlen'
      dsimp only
      split
      · rename_i hm
        exact ih (len - len / 2) (by lia) _ (by lia) (by lia)
          (fun i hi => hq i (base + len / 2) (by lia) (by lia) hm)
          (fun i hi hin => hhi i (by lia) hin)
      · rename_i hm
        refine ih (len - len / 2) (by lia) _ (by lia) (by lia) hlo fun i hi hin => ?_
        cases hqi : q (g i)
        · rfl
        · exact absurd (hq (base + len / 2) i (by lia) hin hqi) hm

/-- When every position can be read and `q` holds on a prefix of the entries, NumPy's binary search
finds the number of entries for which `q` holds. -/
theorem numpySearch?_eq_countP {n : Nat} {get : Nat → Option α} (g : Nat → α) (q : α → Bool)
    (hget : ∀ i < n, get i = some (g i)) (hq : ∀ i k, i ≤ k → k < n → q (g k) → q (g i)) :
    numpySearch? n get q = some ((List.ofFn fun i : Fin n => g i).countP q) := by
  unfold numpySearch?
  split
  · rename_i h
    subst h
    simp
  · rename_i h
    rw [searchLoop?_eq_some get g q n 0 (by lia) (by simpa using hget)]
    obtain ⟨h1, h2, h3⟩ := searchLoop_spec g q n hq n 0 (by lia) (by lia) (by simp)
      (fun i hi hin => by lia)
    congr 1
    refine (countP_eq_of_prefix (by simpa using h1) (fun k hk hkr => ?_)
      (fun k hk hrk => ?_)).symm
    · simpa using h2 k hkr
    · simpa using h3 k hrk (by simpa using hk)

end NumPySearch

namespace NDArray

variable {α : Type u} [Storage α]

/-- When the indices of `sorter` are positions of `x1`, `sortedEntry?` reads the entry
`sortedEntryD`. -/
theorem sortedEntry?_eq_some {x1 : NDArray α} {sorter : NDArray Nat} {x0 : α}
    (hvalid : ∀ i (h : i < sorter.toArray.size), sorter.toArray[i] < x1.toArray.size) {i : Nat}
    (hi : i < sorter.toArray.size) :
    sortedEntry? x1.toArray sorter.toArray i = some (x1.sortedEntryD sorter x0 i) := by
  have hi' : i < Storage.size sorter.buf := by rw [Storage.size_eq]; exact hi
  have hs := hvalid i hi
  have hs' : Storage.get sorter.buf i hi' < Storage.size x1.buf := by
    rw [Storage.size_eq, Storage.get_eq]; exact hs
  simp only [sortedEntry?, sortedEntryD, hi', ↓reduceDIte, hs', getElem?_pos sorter.toArray i hi]
  rw [getElem?_pos x1.toArray _ hs]
  simp [toArray]

/-- The predicate of the entries before which `v` goes: those below it (`right = false`), or not
above it (`right = true`). -/
@[expose] def searchPred (le : α → α → Bool) (right : Bool) (v e : α) : Bool :=
  if right then le e v else !le v e

/-- `searchsortedSorterBy?` when `sorter` and `x1` have the same number of entries: it succeeds
when NumPy's binary search reads only valid positions, for every entry of `x2` (and NumPy's first
position, the middle one, is valid), with the results of the searches. -/
theorem searchsortedSorterBy?_eq (le : α → α → Bool) (x1 x2 : NDArray α) (sorter : NDArray Nat)
    (right : Bool) (hsz : sorter.toArray.size = x1.toArray.size) :
    searchsortedSorterBy? le x1 x2 sorter right =
      if ((x1.toArray.size == 0 ||
          (sortedEntry? x1.toArray sorter.toArray (x1.toArray.size / 2)).isSome) &&
          x2.toArray.all fun v => (numpySearch? x1.toArray.size (sortedEntry? x1.toArray sorter.toArray)
            (searchPred le right v)).isSome) then
        some (x2.map fun v => (numpySearch? x1.toArray.size (sortedEntry? x1.toArray sorter.toArray)
          (searchPred le right v)).getD 0)
      else none := by
  have hn : Storage.size x1.buf = x1.toArray.size := Storage.size_eq _
  have hsz' : Storage.size sorter.buf = Storage.size x1.buf := by
    rw [hn, Storage.size_eq]; exact hsz
  unfold searchsortedSorterBy?
  dsimp only
  simp only [hsz', ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases h0 : Storage.size x1.buf = 0
  · have h0' : x1.toArray.size = 0 := by rw [← hn]; exact h0
    have hcond : ((x1.toArray.size == 0 ||
        (sortedEntry? x1.toArray sorter.toArray (x1.toArray.size / 2)).isSome) &&
        x2.toArray.all fun v => (numpySearch? x1.toArray.size
          (sortedEntry? x1.toArray sorter.toArray) (searchPred le right v)).isSome) = true := by
      simp only [h0', beq_self_eq_true, Bool.true_or, Bool.true_and]
      exact Array.all_eq_true.2 fun _ _ => by simp [numpySearch?]
    rw [hcond]
    simp only [h0, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
    congr 1
    funext v
    simp [h0', numpySearch?]
  · have h0' : ¬ x1.toArray.size = 0 := by rw [← hn]; exact h0
    simp only [h0, ↓reduceDIte]
    by_cases hall : (sorter.toArray.all fun x => decide (x < Storage.size x1.buf)) = true
    · have hvalid : ∀ i (h : i < sorter.toArray.size), sorter.toArray[i] < x1.toArray.size := by
        intro i hi
        have := Array.all_eq_true.1 hall i hi
        simpa [hn] using this
      have hget := fun i (hi : i < x1.toArray.size) => sortedEntry?_eq_some
        (x0 := Storage.get x1.buf 0 (by lia)) hvalid (i := i) (by lia)
      have hs : ∀ v, numpySearch? x1.toArray.size (sortedEntry? x1.toArray sorter.toArray)
          (searchPred le right v) = some (searchLoop (x1.sortedEntryD sorter
            (Storage.get x1.buf 0 (by lia))) (searchPred le right v) 0 x1.toArray.size) := by
        intro v
        unfold numpySearch?
        simp only [h0', ↓reduceIte]
        exact searchLoop?_eq_some _ _ _ _ 0 (by lia) fun i hi => hget i (by lia)
      have hmid := hget (x1.toArray.size / 2) (by lia)
      have hcond : ((x1.toArray.size == 0 ||
          (sortedEntry? x1.toArray sorter.toArray (x1.toArray.size / 2)).isSome) &&
          x2.toArray.all fun v => (numpySearch? x1.toArray.size
            (sortedEntry? x1.toArray sorter.toArray) (searchPred le right v)).isSome) = true := by
        simp only [hmid, Option.isSome_some, Bool.or_true, Bool.true_and]
        exact Array.all_eq_true.2 fun _ _ => by simp only [hs, Option.isSome_some]
      rw [hcond]
      simp only [hall, ↓reduceIte]
      simp only [hs, Option.getD_some, hn]
      cases right <;> rfl
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      have hb : (x1.toArray.size == 0) = false := by rw [beq_eq_false_iff_ne]; exact h0'
      simp only [hn, hb, Bool.false_or]
      rfl

/-- `searchsortedSorterBy?` has the shape of the searched values `x2`. -/
theorem shape_searchsortedSorterBy? (le : α → α → Bool) {x1 x2 : NDArray α} {sorter : NDArray Nat}
    {right : Bool} {r : NDArray Nat} (h : searchsortedSorterBy? le x1 x2 sorter right = some r) :
    r.shape = x2.shape := by
  by_cases hsz : sorter.toArray.size = x1.toArray.size
  · rw [searchsortedSorterBy?_eq le x1 x2 sorter right hsz] at h
    split at h
    · cases h; rfl
    · cases h
  · have hsz' : Storage.size sorter.buf ≠ Storage.size x1.buf := by
      rw [Storage.size_eq, Storage.size_eq]; exact hsz
    simp [searchsortedSorterBy?, hsz'] at h

/-- `searchsortedSorterBy?` succeeds exactly when `sorter` and `x1` have the same number of entries
and NumPy's binary search reads only valid positions: for every entry of `x2`, and the middle
position, which NumPy reads first even when `x2` is empty. -/
theorem isSome_searchsortedSorterBy?_iff (le : α → α → Bool) (x1 x2 : NDArray α)
    (sorter : NDArray Nat) (right : Bool) :
    (searchsortedSorterBy? le x1 x2 sorter right).isSome ↔
      sorter.toArray.size = x1.toArray.size ∧
        (x1.toArray.size = 0 ∨
          (sortedEntry? x1.toArray sorter.toArray (x1.toArray.size / 2)).isSome) ∧
        ∀ j (hj : InBounds j x2.shape), (numpySearch? x1.toArray.size
          (sortedEntry? x1.toArray sorter.toArray) (searchPred le right x2[j])).isSome := by
  by_cases hsz : sorter.toArray.size = x1.toArray.size
  · rw [searchsortedSorterBy?_eq le x1 x2 sorter right hsz]
    have hx2 : (x2.toArray.all fun v => (numpySearch? x1.toArray.size
          (sortedEntry? x1.toArray sorter.toArray) (searchPred le right v)).isSome) = true ↔
        ∀ j (hj : InBounds j x2.shape), (numpySearch? x1.toArray.size
          (sortedEntry? x1.toArray sorter.toArray) (searchPred le right x2[j])).isSome := by
      rw [Array.all_eq_true]
      constructor
      · intro h j hj
        have := h (flatIndex x2.shape j) (by simpa using flatIndex_lt hj)
        rwa [← getElem_eq_toArray x2 j hj] at this
      · intro h k hk
        have hk' : k < x2.shape.size := by simpa using hk
        have := h _ (inBounds_unflattenIndex hk')
        rwa [← getElem_toArray x2 k hk] at this
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      simp only [Option.isSome_some, true_iff]
      exact ⟨hsz, hc.1, hx2.1 hc.2⟩
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro _ h1 h2
      exact hc ⟨h1, hx2.2 h2⟩
  · have hsz' : Storage.size sorter.buf ≠ Storage.size x1.buf := by
      rw [Storage.size_eq, Storage.size_eq]; exact hsz
    have : searchsortedSorterBy? le x1 x2 sorter right = none := by
      unfold searchsortedSorterBy?
      simp [hsz']
    rw [this]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro h
    exact absurd h hsz

/-- Each entry of `searchsortedSorterBy?` is the result of NumPy's binary search for the entry of
`x2` among the entries of `x1` in the order of `sorter` (`sortedEntry?`): the number of entries
before which it goes, when they are sorted (`searchsortedSorterBy?_eq_countP`). -/
theorem getElem_searchsortedSorterBy? (le : α → α → Bool) {x1 x2 : NDArray α} {sorter : NDArray Nat}
    {right : Bool} {r : NDArray Nat} (h : searchsortedSorterBy? le x1 x2 sorter right = some r)
    (j : List Nat) (hj : InBounds j r.shape) :
    numpySearch? x1.toArray.size (sortedEntry? x1.toArray sorter.toArray)
      (searchPred le right (x2[j]'(shape_searchsortedSorterBy? le h ▸ hj))) = some r[j] := by
  have hj2 : InBounds j x2.shape := shape_searchsortedSorterBy? le h ▸ hj
  have hsome := (isSome_searchsortedSorterBy?_iff le x1 x2 sorter right).1 (by simp [h])
  rw [searchsortedSorterBy?_eq le x1 x2 sorter right hsome.1] at h
  split at h
  · cases h
    rw [getElem_map]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hsome.2.2 j hj2)
    show _ = some ((numpySearch? _ _ (searchPred le right (x2[j]'hj2))).getD 0)
    rw [hx]
    rfl
  · cases h

/-- When the indices of `sorter` are positions of `x1`, `searchsortedSorterBy?` succeeds. -/
theorem isSome_searchsortedSorterBy?_of_valid (le : α → α → Bool) (x1 x2 : NDArray α)
    (sorter : NDArray Nat) (right : Bool) (hsz : sorter.toArray.size = x1.toArray.size)
    (hvalid : ∀ i (h : i < sorter.toArray.size), sorter.toArray[i] < x1.toArray.size) :
    (searchsortedSorterBy? le x1 x2 sorter right).isSome := by
  rw [isSome_searchsortedSorterBy?_iff]
  refine ⟨hsz, ?_⟩
  by_cases h0 : x1.toArray.size = 0
  · exact ⟨Or.inl h0, fun j hj => by simp [numpySearch?, h0]⟩
  · have hget := fun i (hi : i < x1.toArray.size) => sortedEntry?_eq_some
      (x0 := x1.toArray[0]'(by lia)) hvalid (i := i) (by lia)
    refine ⟨Or.inr (by rw [hget _ (by lia)]; rfl), fun j hj => ?_⟩
    unfold numpySearch?
    simp only [h0, ↓reduceIte]
    rw [searchLoop?_eq_some _ _ _ _ 0 (by lia) fun i hi => hget i (by lia)]
    rfl

omit [Storage α] in
/-- When `q` holds on a prefix of the list `l`, NumPy's binary search on its entries finds the number
of entries for which `q` holds. -/
theorem numpySearch?_eq_countP_of_list {get : Nat → Option α} (l : List α) (q : α → Bool)
    (hget : ∀ i (h : i < l.length), get i = some l[i]) (hq : IsPrefixPred l.toArray q) :
    numpySearch? l.length get q = some (l.countP q) := by
  cases l with
  | nil => simp [numpySearch?]
  | cons x xs =>
    have hl : List.ofFn (fun i : Fin (x :: xs).length => (x :: xs).getD i x) = x :: xs := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD]
    have := numpySearch?_eq_countP (n := (x :: xs).length) (get := get) (fun i => (x :: xs).getD i x)
      q (fun i hi => by rw [hget i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl)
      (fun i k hik hk hqk => by
        have hi : i < (x :: xs).length := by lia
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem hi, Option.getD_some] at hqk ⊢
        have := hq i k (by simpa using hi) (by simpa using hk) hik (by simpa using hqk)
        simpa using this)
    rw [this, hl]

/-- When the indices of `sorter` are positions of `x1` and the entries `x1[sorter[i]]` are sorted
for a transitive comparison `le`, the entry of `searchsortedSorterBy?` at `j` is the number of them
before which `x2[j]` goes: those below it (`right = false`) or not above it (`right = true`). -/
theorem searchsortedSorterBy?_eq_countP (le : α → α → Bool)
    (trans : ∀ a b c : α, le a b → le b c → le a c) {x1 x2 : NDArray α} {sorter : NDArray Nat}
    {right : Bool} {r : NDArray Nat} (h : searchsortedSorterBy? le x1 x2 sorter right = some r)
    (hvalid : ∀ i (h : i < sorter.toArray.size), sorter.toArray[i] < x1.toArray.size)
    (hs : (List.ofFn fun i : Fin sorter.toArray.size =>
      x1.toArray[sorter.toArray[i]]'(hvalid i i.2)).Pairwise fun a b => le a b)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = (List.ofFn fun i : Fin sorter.toArray.size =>
      x1.toArray[sorter.toArray[i]]'(hvalid i i.2)).countP
        (searchPred le right (x2[j]'(shape_searchsortedSorterBy? le h ▸ hj))) := by
  have hsz := ((isSome_searchsortedSorterBy?_iff le x1 x2 sorter right).1 (by simp [h])).1
  have hr := getElem_searchsortedSorterBy? le h j hj
  generalize hl : (List.ofFn fun i : Fin sorter.toArray.size =>
    x1.toArray[sorter.toArray[i]]'(hvalid i i.2)) = l at hs ⊢
  have hlen : l.length = x1.toArray.size := by rw [← hl, List.length_ofFn, hsz]
  rw [← hlen] at hr
  rw [numpySearch?_eq_countP_of_list l _ (fun i hi => ?_)
    (by
      have := isPrefixPred_of_sorted (xs := l.toArray) trans (by simpa using hs)
        (x2[j]'(shape_searchsortedSorterBy? le h ▸ hj)) right
      exact this)] at hr
  · exact (Option.some.inj hr).symm
  · subst hl
    have hi' : i < sorter.toArray.size := by simpa using hi
    simp [sortedEntry?, getElem?_pos sorter.toArray i hi', getElem?_pos x1.toArray sorter.toArray[i] (hvalid i hi')]

/-- `searchsortedSorter?` is `searchsortedSorterBy?` in NumPy's order when `x1` and `sorter` are
1-dimensional, and fails otherwise. -/
theorem searchsortedSorter?_eq [SortOrder α] (x1 x2 : NDArray α) (sorter : NDArray Nat)
    (right : Bool) :
    searchsortedSorter? x1 x2 sorter right =
      if x1.ndim = 1 ∧ sorter.ndim = 1 then searchsortedSorterBy? SortOrder.le x1 x2 sorter right
      else none := by
  rfl

/-- `searchsortedSorter!` is `searchsortedSorter?` when it succeeds. -/
theorem searchsortedSorter!_eq_of_searchsortedSorter? [SortOrder α] {x1 x2 : NDArray α}
    {sorter : NDArray Nat} {right : Bool} {r : NDArray Nat}
    (h : searchsortedSorter? x1 x2 sorter right = some r) :
    searchsortedSorter! x1 x2 sorter right = r := by
  unfold searchsortedSorter!
  rw [h]
  rfl

end NDArray

/-! ### `nonzero` -/

namespace NDArray

variable {α : Type u} [Storage α]

/-- The 1-dimensional array with entries `xs`: its entry at `[k]` is `xs[k]`. -/
theorem getElem_ofList1 (xs : List α) (j : List Nat) (hj : InBounds j (ofList1 xs).shape) :
    (ofList1 xs)[j] = xs[j.headD 0]'(by
      match j, hj with
      | [k], hj => simpa [ofList1, ofArray1] using hj.1) := by
  match j, hj with
  | [k], hj => simp [ofList1, ofArray1, flatIndex]

/-- `ofList1 xs` is 1-dimensional, of length the length of `xs`. -/
@[simp] theorem shape_ofList1 (xs : List α) : (ofList1 xs).shape = [xs.length] := by
  simp [ofList1, ofArray1]

/-- The multi-indices of `nonzeroIndicesBy` come in row-major order. -/
theorem pairwise_nonzeroIndicesBy (p : α → Bool) (a : NDArray α) :
    (nonzeroIndicesBy p a).Pairwise fun i j => flatIndex a.shape i < flatIndex a.shape j := by
  have hz : a.toList.zipIdx.Pairwise fun x y => x.2 < y.2 := by
    have := List.pairwise_lt_range' (s := 0) (n := a.toList.length)
    rw [← List.zipIdx_map_snd, List.pairwise_map] at this
    exact this
  unfold nonzeroIndicesBy
  rw [List.pairwise_map]
  refine (hz.filter _).imp_of_mem fun {x y} hx hy hxy => ?_
  have hx' := (List.mem_zipIdx' (List.mem_filter.1 hx).1).1
  have hy' := (List.mem_zipIdx' (List.mem_filter.1 hy).1).1
  rw [flatIndex_unflattenIndex (by simpa using hx'), flatIndex_unflattenIndex (by simpa using hy')]
  exact hxy

/-- `nonzeroBy` gives one array per axis. -/
@[simp] theorem length_nonzeroBy (p : α → Bool) (a : NDArray α) : (nonzeroBy p a).length = a.ndim := by
  simp [nonzeroBy]

/-- `positions` lists the positions of the entries for which `p` holds, in increasing order. -/
theorem toList_positions (p : α → Bool) (b : Storage.Buf α) :
    (Storage.positions p b).toList =
      ((Storage.toArray b).toList.zipIdx.filter (p ·.1)).map (·.2) := by
  unfold Storage.positions
  rw [ufold_eq_fold]
  have hs := Storage.size_eq b
  refine fold_induction (n := Storage.size b) _ #[]
    (fun k (acc : Array Nat) => acc.toList =
      (((Storage.toArray b).toList.zipIdx.take k).filter (p ·.1)).map (·.2)) (by simp) ?_
    |>.trans ?_
  · intro k hk acc ih
    have hk' : k < (Storage.toArray b).toList.zipIdx.length := by simp; lia
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.filter_append,
      List.map_append, ← ih]
    simp only [List.getElem_zipIdx, Storage.get_eq', Array.getElem_toList]
    split <;> simp_all
  · rw [List.take_of_length_le (by simp; lia)]

/-- The coordinate along axis `d` of the multi-index of position `k` in the row-major order of `s`.
-/
theorem getD_unflattenIndex : {s : Shape} → {d k : Nat} → d < s.length → k < Shape.size s →
    (unflattenIndex s k).getD d 0 = k / Shape.size (s.drop (d + 1)) % s.getD d 0
  | n :: s, 0, k, _, hk => by
    have hs : 0 < Shape.size s := by
      rcases Nat.eq_zero_or_pos (Shape.size s) with h | h
      · simp [h] at hk
      · exact h
    simp only [unflattenIndex_cons, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
      List.getD_cons_zero]
    rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hs).2 (by simpa [size_cons] using hk))]
  | n :: s, d + 1, k, hd, hk => by
    have hs : 0 < Shape.size s := by
      rcases Nat.eq_zero_or_pos (Shape.size s) with h | h
      · simp [h] at hk
      · exact h
    have hd' : d < s.length := by simpa using hd
    simp only [unflattenIndex_cons, List.getD_cons_succ, List.drop_succ_cons]
    rw [getD_unflattenIndex hd' (Nat.mod_lt _ hs)]
    conv =>
      lhs; rw [size_eq_lanes hd', Nat.mul_comm, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]

/-- `ofArrayLoop` is `ofArray`. -/
theorem ofArrayLoop_eq (s : Shape) (xs : Array α) (h : xs.size = s.size) :
    ofArrayLoop s xs h = ofArray s xs h := by
  rw [ext_iff']
  refine ⟨rfl, ?_⟩
  rw [toArray_ofArray]
  simp [ofArrayLoop, toArray]

/-- `ofArrayMap f xs` is the 1-dimensional array of `xs.map f`. -/
theorem ofArrayMap_eq {β : Type v} (f : β → α) (xs : Array β) :
    ofArrayMap f xs = ofArrayLoop [(xs.map f).size] (xs.map f) (by simp) := by
  rw [ext_iff']
  refine ⟨by simp [ofArrayMap, ofArrayLoop], ?_⟩
  simp only [ofArrayMap, ofArrayLoop, toArray, Storage.toArray_ofFn]
  apply Array.ext (by simp)
  intro i h1 h2
  simp

/-- The array `d` of `nonzeroBy p a` lists the coordinates along axis `d` of the entries for which
`p` holds, in row-major order. -/
theorem getElem_nonzeroBy (p : α → Bool) (a : NDArray α) (d : Nat) (hd : d < (nonzeroBy p a).length) :
    (nonzeroBy p a)[d] = ofList1 ((nonzeroIndicesBy p a).map (·.getD d 0)) := by
  have hd' : d < a.shape.length := by simpa [nonzeroBy, ndim] using hd
  simp only [nonzeroBy, List.getElem_map, List.getElem_range, ofList1, ofArrayMap_eq,
    ofArrayLoop_eq,
    ofArray1]
  have e : ((Storage.positions p a.buf).map fun k =>
      k / Shape.size (a.shape.drop (d + 1)) % a.shape.getD d 0) =
      ((nonzeroIndicesBy p a).map (·.getD d 0)).toArray := by
    apply Array.toList_inj.1
    rw [Array.toList_map, toList_positions, List.toList_toArray, nonzeroIndicesBy, List.map_map,
      List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx' := (List.mem_zipIdx' (List.mem_filter.1 hx).1).1
    have hx'' : x.2 < Shape.size a.shape := by
      have := a.size_toArray; simp only [toArray] at this; simpa [this] using hx'
    simp only [Function.comp, getD_unflattenIndex hd' hx'']
  simp only [e]

/-- `nonzero?` succeeds on arrays with at least one axis. -/
theorem nonzero?_eq [Truthy α] {a : NDArray α} (h : a.ndim ≠ 0) : a.nonzero? = some a.nonzero := by
  simp [nonzero?, h]

/-- `nonzero?` succeeds exactly on arrays with at least one axis (NumPy rejects 0-dimensional
arrays). -/
theorem isSome_nonzero?_iff [Truthy α] (a : NDArray α) : a.nonzero?.isSome ↔ a.ndim ≠ 0 := by
  by_cases h : a.ndim = 0 <;> simp [nonzero?, h]

/-- `nonzero` is `nonzeroBy` for NumPy's truth values. -/
theorem nonzero_eq [Truthy α] (a : NDArray α) : a.nonzero = nonzeroBy Truthy.isNonzero a := by
  rfl

/-- `nonzero` gives one array per axis. -/
@[simp] theorem length_nonzero [Truthy α] (a : NDArray α) : a.nonzero.length = a.ndim := by
  rw [nonzero_eq, length_nonzeroBy]

/-- The array `d` of `nonzero` lists the coordinates along axis `d` of the nonzero entries of `a`, in
row-major order (`mem_nonzeroIndicesBy`, `pairwise_nonzeroIndicesBy`). -/
theorem getElem_nonzero [Truthy α] (a : NDArray α) (d : Nat) (hd : d < a.nonzero.length) :
    a.nonzero[d] = ofList1 ((nonzeroIndicesBy Truthy.isNonzero a).map (·.getD d 0)) := by
  simp only [nonzero_eq]
  exact getElem_nonzeroBy _ a d _

/-! ### `count_nonzero` -/

/-- Counting with a fold from `n` adds the number of entries for which `p` holds. -/
theorem foldl_count_eq {β : Type u} (p : β → Bool) (l : List β) (n : Nat) :
    l.foldl (fun c x => if p x then c + 1 else c) n = n + l.countP p := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, List.countP_cons]
    split <;> lia

/-- The shape of `countNonzeroBy`: the shape of the reduction along the axes of `m`. -/
@[simp] theorem shape_countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.countNonzeroBy p m hm keepdims).shape = reduceShape m a.shape keepdims := by
  rw [countNonzeroBy, reduceFold_eq, shape_reduce]

/-- The entry of `countNonzeroBy` at `j` is the number of entries of the fiber of `j` for which `p`
holds. -/
theorem getElem_countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (j : List Nat) (hj : InBounds j (a.countNonzeroBy p m hm keepdims).shape) :
    (a.countNonzeroBy p m hm keepdims)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by rwa [shape_countNonzeroBy] at hj))).toList.countP p := by
  have e : a.countNonzeroBy p m hm keepdims =
      a.reduce (·.foldl (fun c x => if p x then c + 1 else c) 0) m hm keepdims := by
    rw [countNonzeroBy, reduceFold_eq]
  rw [getElem_congr_coll e]
  refine (getElem_reduce _ a m hm keepdims j _).trans ?_
  rw [foldl_eq, ← Array.foldl_toList, foldl_count_eq, Nat.zero_add]
  rfl

/-- `countNonzero?` succeeds exactly on valid axes: in range and not repeated (`axisMask`). -/
theorem isSome_countNonzero?_iff [Truthy α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : (a.countNonzero? axis keepdims).isSome ↔ (axisMask a.ndim axis).isSome := by
  simp only [countNonzero?]
  split <;> rename_i h <;> simp [h]

/-- `countNonzero?` succeeds on valid axes. -/
theorem countNonzero?_eq [Truthy α] {a : NDArray α} {axis : Option (List Int)} {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.countNonzero? axis keepdims =
      some (a.countNonzeroBy Truthy.isNonzero m (length_axisMask hm) keepdims) := by
  simp only [countNonzero?]
  split
  · rename_i m' h; rw [hm] at h; cases h; rfl
  · rename_i h; rw [hm] at h; cases h

/-- `countNonzero!` is `countNonzero?` on valid axes. -/
theorem countNonzero!_eq [Truthy α] {a : NDArray α} {axis : Option (List Int)} {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.countNonzero! axis keepdims = a.countNonzeroBy Truthy.isNonzero m (length_axisMask hm) keepdims := by
  unfold countNonzero!
  rw [countNonzero?_eq hm]
  rfl

end NDArray

end Numeric
