/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sort
public import Numeric.Properties.NDArray.Sort
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort

/-!
# Searching

The array API's `searchsorted`, `nonzero` and `count_nonzero`.

* `searchsorted x1 x2` finds, by bisection, where each entry of `x2` would be inserted in the sorted
  1-dimensional array `x1`. `getElem_searchsorted` gives each entry as `bisect`, and, when `x1` is
  sorted for a transitive comparison, `searchsorted_eq_countP` says that it is the number of entries of
  `x1` before which the entry of `x2` goes: those below it (`side = left`), or not above it
  (`side = right`).
* `searchsortedSorter? x1 x2 sorter` is NumPy's `searchsorted` with `sorter`: it searches `x1` read
  in the order of `sorter`, with NumPy's own probes, and fails when a probed index of `sorter` is out
  of range, as NumPy does (`getElem_searchsortedSorterBy?`, `searchsortedSorterBy?_eq_countP`).
* `nonzero a` lists, for each axis, the coordinates of the nonzero entries of `a` in row-major order
  (`nonzeroIndices`, characterized by `mem_nonzeroIndices` and `pairwise_nonzeroIndices`).
* `countNonzero` counts the nonzero entries along some axes; it is a reduction (`Reduce.lean`).

Indices are natural numbers. NumPy returns them as `int64` arrays.

Which entries are nonzero is given by the class `Truthy`: NumPy's truth value of numbers, for which
NaN is nonzero and `-0.0` is zero.

`searchsortedBy`, `searchsortedSorterBy?` and `nonzeroBy` are specifications, which the kernel
evaluates: the bisection and NumPy's search are written with fuel (`bisectFuel`,
`searchLoopFuel?`), and `nonzeroBy` reads the coordinates of `nonzeroIndicesBy`. Their code is in
`*Impl` twins, which read the buffers in place. The operations of the array API (`searchsorted`,
`nonzero`, `countNonzero?`, …) are compositions of them, exposed so that the kernel evaluates them
too.
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### Bisection -/

section Bisect

variable {α : Type u}

/-- The first position `k` in `[lo, hi)` such that `q xs[k]` is false, found by bisection: `hi` if
there is none. When `q` holds on a prefix of `xs` and fails after it, this is the length of the
prefix (`bisect_spec`). -/
@[expose] def bisect (xs : Array α) (q : α → Bool) (lo hi : Nat) (hhi : hi ≤ xs.size) : Nat :=
  if h : lo < hi then
    if q (xs[(lo + hi) / 2]'(by lia)) then bisect xs q ((lo + hi) / 2 + 1) hi hhi
    else bisect xs q lo ((lo + hi) / 2) (by lia)
  else lo
termination_by hi - lo

/-- `q` holds on a prefix of `xs` and fails after it. -/
@[expose] def IsPrefixPred (xs : Array α) (q : α → Bool) : Prop :=
  ∀ i k (hi : i < xs.size) (hk : k < xs.size), i ≤ k → q xs[k] → q xs[i]

/-- `bisect xs q lo hi`, by structural recursion on `n`, which must be at least `hi - lo`
(`bisectFuel_eq_bisect`). The kernel evaluates it, while `bisect` recurses by well-founded
recursion. -/
@[expose] def bisectFuel (xs : Array α) (q : α → Bool) : Nat → (lo hi : Nat) → hi ≤ xs.size → Nat
  | 0, lo, _, _ => lo
  | n + 1, lo, hi, hhi =>
    if h : lo < hi then
      if q (xs[(lo + hi) / 2]'(by lia)) then bisectFuel xs q n ((lo + hi) / 2 + 1) hi hhi
      else bisectFuel xs q n lo ((lo + hi) / 2) (by lia)
    else lo

theorem bisectFuel_eq_bisect (xs : Array α) (q : α → Bool) :
    ∀ (n lo hi : Nat) (hhi : hi ≤ xs.size), hi - lo ≤ n →
      bisectFuel xs q n lo hi hhi = bisect xs q lo hi hhi
  | 0, lo, hi, hhi, hn => by
    rw [bisectFuel, bisect]
    simp only [show ¬ lo < hi by lia, ↓reduceDIte]
  | n + 1, lo, hi, hhi, hn => by
    rw [bisectFuel, bisect]
    split
    · split
      · exact bisectFuel_eq_bisect xs q n _ hi hhi (by lia)
      · exact bisectFuel_eq_bisect xs q n lo _ _ (by lia)
    · rfl

end Bisect

/-- `bisect` on the entries of a buffer, read in place. -/
@[specialize]
def Storage.bisectBuf {α : Type u} [Storage α] (b : Storage.Buf α) (q : α → Bool) (lo hi : Nat)
    (hhi : hi ≤ Storage.size b) : Nat :=
  if h : lo < hi then
    if q (Storage.get b ((lo + hi) / 2) (by lia)) then
      Storage.bisectBuf b q ((lo + hi) / 2 + 1) hi hhi
    else Storage.bisectBuf b q lo ((lo + hi) / 2) (by lia)
  else lo
termination_by hi - lo

/-! ### `searchsorted` -/

namespace NDArray

variable {α : Type u} [Storage α]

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

/-- The predicate of the entries before which `v` goes: those below it (`right = false`), or not
above it (`right = true`). -/
@[expose] def searchPred (le : α → α → Bool) (right : Bool) (v e : α) : Bool :=
  if right then le e v else !le v e

/-- The positions at which the entries of `x2` would be inserted in `x1`, sorted for the comparison
`le`, to keep it sorted: before the first entry not below them (`right = false`, NumPy's
`side='left'`) or after the last entry not above them (`right = true`). The entries of `x1` are
taken in row-major order, and each position is found by bisection (`bisect`, written `bisectFuel`,
which the kernel evaluates: `bisectFuel_eq_bisect`). When `x1` is not sorted, the result is that of
the bisection, which need not be NumPy's: NumPy 2.5.5 probes `x1` with a branchless search, which
`numpySearch?` reproduces and `searchsortedSorterBy?` follows. This is the specification; the code
is `searchsortedByImpl` (`searchsortedBy_eq_searchsortedByImpl`). -/
@[expose] noncomputable def searchsortedBy (le : α → α → Bool) (x1 x2 : NDArray α)
    (right : Bool := false) : NDArray Nat :=
  x2.map fun v =>
    bisectFuel x1.toArray (searchPred le right v) x1.toArray.size 0 x1.toArray.size (Nat.le_refl _)

/-- `searchsortedBy`, bisecting the buffer of `x1` in place. -/
@[specialize] def searchsortedByImpl (le : α → α → Bool) (x1 x2 : NDArray α)
    (right : Bool := false) : NDArray Nat :=
  x2.map fun v =>
    if right then Storage.bisectBuf x1.buf (fun e => le e v) 0 _ (Nat.le_refl _)
    else Storage.bisectBuf x1.buf (fun e => !le v e) 0 _ (Nat.le_refl _)

/-- The code of `searchsortedBy` computes `searchsortedBy`. -/
@[csimp] theorem searchsortedBy_eq_searchsortedByImpl : @searchsortedBy = @searchsortedByImpl := by
  funext α _ le x1 x2 right
  simp only [searchsortedBy, searchsortedByImpl]
  congr 1
  funext v
  rw [bisectFuel_eq_bisect _ _ _ _ _ _ (by lia)]
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, bisectBuf_eq] <;>
    exact bisect_congr (Storage.size_eq x1.buf).symm _ _

variable (le : α → α → Bool) (x1 x2 : NDArray α) (right : Bool)

/-- `searchsorted` in NumPy's ascending order, in which NaNs come last. -/
@[expose, specialize]
def searchsorted [SortOrder α] (x1 x2 : NDArray α) (right : Bool := false) : NDArray Nat :=
  searchsortedBy SortOrder.le x1 x2 right

/-- `searchsorted` as in the array API: `x1` must be 1-dimensional, as NumPy requires. -/
@[expose, specialize]
def searchsorted? [SortOrder α] (x1 x2 : NDArray α) (right : Bool := false) : Option (NDArray Nat) :=
  if x1.ndim = 1 then some (searchsorted x1 x2 right) else none

/-- `searchsorted` as in NumPy. Panics unless `x1` is 1-dimensional. -/
@[specialize]
def searchsorted! [SortOrder α] (x1 x2 : NDArray α) (right : Bool := false) : NDArray Nat :=
  getOrPanic (searchsorted? x1 x2 right) "searchsorted: x1 must be 1-dimensional"

end NDArray

/-! ### NumPy's binary search, and `searchsorted` with a sorter

NumPy 2.5.5 searches for each key by halving an interval of candidates `[base, base + len]` that
contains its insertion position: it compares the key with the entry at `base + len / 2` (`base` moves
there if that entry comes before the key), keeps `len - len / 2` candidates, and stops at
`len = 1` with a last comparison with the entry at `base` (`argbinsearch` in
`numpy/_core/src/npysort/binsearch.cpp`). With a sorter, the entry at position `i` is
`x1[sorter[i]]`, and NumPy raises when the search reads an index of the sorter out of range, but
only then. `numpySearch?` is this search, `none` when it reads an invalid position; on sorted
entries it finds the number of entries before the key, as `bisect` does (`numpySearch?_eq_countP`).
-/

section NumPySearch

variable {α : Type u}

/-- The loop of NumPy's binary search, with the candidates `[base, base + len]` for the insertion
position of a key, where `q e` says that the entry `e` comes before the key: the entry at position
`i` is `get i`, and the search fails if it reads a position where `get` is `none`. -/
@[expose] def searchLoop? (get : Nat → Option α) (q : α → Bool) (base len : Nat) : Option Nat :=
  if len ≤ 1 then (get base).map fun e => if q e then base + 1 else base
  else
    match get (base + len / 2) with
    | none => none
    | some e => searchLoop? get q (if q e then base + len / 2 else base) (len - len / 2)
termination_by len
decreasing_by lia

/-- `searchLoop? get q base len`, by structural recursion on `n`, which must be at least `len - 1`
(`searchLoopFuel?_eq`). The kernel evaluates it, while `searchLoop?` recurses by well-founded
recursion. -/
@[expose] def searchLoopFuel? (get : Nat → Option α) (q : α → Bool) :
    Nat → Nat → Nat → Option Nat
  | 0, base, _ => (get base).map fun e => if q e then base + 1 else base
  | n + 1, base, len =>
    if len ≤ 1 then (get base).map fun e => if q e then base + 1 else base
    else
      match get (base + len / 2) with
      | none => none
      | some e => searchLoopFuel? get q n (if q e then base + len / 2 else base) (len - len / 2)

theorem searchLoopFuel?_eq (get : Nat → Option α) (q : α → Bool) :
    ∀ (n base len : Nat), len ≤ n + 1 → searchLoopFuel? get q n base len = searchLoop? get q base len
  | 0, base, len, h => by
    rw [searchLoopFuel?, searchLoop?]
    simp only [show len ≤ 1 by lia, ↓reduceIte]
  | n + 1, base, len, h => by
    rw [searchLoopFuel?, searchLoop?]
    by_cases hl : len ≤ 1
    · simp only [hl, ↓reduceIte]
    · simp only [hl, ↓reduceIte]
      cases get (base + len / 2) with
      | none => rfl
      | some e => exact searchLoopFuel?_eq get q n _ _ (by lia)

/-- NumPy's binary search for a key among `n` entries, where `q e` says that the entry `e` comes
before the key: `0` without entries, otherwise `searchLoop?` from the candidates `[0, n]` (written
`searchLoopFuel?`, which the kernel evaluates: `numpySearch?_eq`). It fails if it reads a position
where `get` is `none`. -/
@[expose] def numpySearch? (n : Nat) (get : Nat → Option α) (q : α → Bool) : Option Nat :=
  if n = 0 then some 0 else searchLoopFuel? get q n 0 n

theorem numpySearch?_eq (n : Nat) (get : Nat → Option α) (q : α → Bool) :
    numpySearch? n get q = if n = 0 then some 0 else searchLoop? get q 0 n := by
  rw [numpySearch?, searchLoopFuel?_eq _ _ _ _ _ (by lia)]

/-- `searchLoop?` when every position can be read: the loop of the code of
`searchsortedSorterBy?` (`searchLoop?_eq_some`). -/
@[specialize] def searchLoop (get : Nat → α) (q : α → Bool) (base len : Nat) : Nat :=
  if len ≤ 1 then (if q (get base) then base + 1 else base)
  else
    let half := len / 2
    searchLoop get q (if q (get (base + half)) then base + half else base) (len - half)
termination_by len
decreasing_by lia

/-- The entry of `xs` at the position `sorter[i]`, or `none` if `i` or `sorter[i]` is out of range:
the entries of `xs` in the order of a sorter. -/
@[expose] def sortedEntry? (xs : Array α) (sorter : Array Nat) (i : Nat) : Option α :=
  match sorter[i]? with
  | some s => xs[s]?
  | none => none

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

end NumPySearch

namespace NDArray

variable {α : Type u} [Storage α]

/-- The entry of `x1` at the position `sorter[i]`, for valid positions; `x0` otherwise. -/
@[inline] def sortedEntryD (x1 : NDArray α) (sorter : NDArray Nat) (x0 : α) (i : Nat) : α :=
  if h : i < Storage.size sorter.buf then
    let s := Storage.get sorter.buf i h
    if h' : s < Storage.size x1.buf then Storage.get x1.buf s h' else x0
  else x0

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

/-- NumPy's `searchsorted(x1, x2, side, sorter)`, for the comparison `le`: the positions at which
the entries of `x2` would be inserted in the entries of `x1` taken in the order of `sorter` (the
entry at position `i` is `x1[sorter[i]]`, the entries of `x1` being in row-major order). Each entry is
found by NumPy's binary search (`numpySearch?`, `getElem_searchsortedSorterBy?`): before the first
entry not below it (`right = false`, NumPy's `side='left'`) or after the last entry not above it
(`right = true`). When the entries are sorted in this order, this is the number of entries before
the key (`searchsortedSorterBy?_eq_countP`), as for `searchsortedBy`; otherwise it is NumPy's result.

Returns `none` where NumPy raises: if `sorter` and `x1` have different numbers of entries, or if the
search reads an index of `sorter` that is not a position of `x1`. NumPy reads the middle position
of the sorter even when `x2` is empty. This is the specification; the code is
`searchsortedSorterByImpl?` (`searchsortedSorterBy?_eq_searchsortedSorterByImpl?`). -/
@[expose] noncomputable def searchsortedSorterBy? (le : α → α → Bool) (x1 x2 : NDArray α)
    (sorter : NDArray Nat) (right : Bool := false) : Option (NDArray Nat) :=
  let n := x1.toArray.size
  let get := sortedEntry? x1.toArray sorter.toArray
  if sorter.toArray.size ≠ n then none
  else if (n == 0 || (get (n / 2)).isSome) &&
      x2.toList.all fun v => (numpySearch? n get (searchPred le right v)).isSome then
    some (x2.map fun v => (numpySearch? n get (searchPred le right v)).getD 0)
  else none

/-- `searchsortedSorterBy?`, reading the buffers in place when every index of `sorter` is a
position of `x1`. -/
@[specialize] def searchsortedSorterByImpl? (le : α → α → Bool) (x1 x2 : NDArray α)
    (sorter : NDArray Nat) (right : Bool := false) : Option (NDArray Nat) :=
  let n := Storage.size x1.buf
  if Storage.size sorter.buf ≠ n then none
  else if h0 : n = 0 then some (x2.map fun _ => 0)
  else if sorter.toArray.all (· < n) then
    -- The fast path: every entry can be read.
    let x0 := Storage.get x1.buf 0 (by lia)
    if right then some (x2.map fun v => searchLoop (x1.sortedEntryD sorter x0) (fun e => le e v) 0 n)
    else some (x2.map fun v => searchLoop (x1.sortedEntryD sorter x0) (fun e => !le v e) 0 n)
  else
    -- NumPy raises if a search reads an invalid index of the sorter.
    let get := sortedEntry? x1.toArray sorter.toArray
    let q := fun (v e : α) => if right then le e v else !le v e
    if (get (n / 2)).isSome && x2.toArray.all fun v => (numpySearch? n get (q v)).isSome then
      some (x2.map fun v => (numpySearch? n get (q v)).getD 0)
    else none

/-- `searchsortedSorterByImpl?` when `sorter` and `x1` have the same number of entries: it succeeds
when NumPy's binary search reads only valid positions, for every entry of `x2` (and NumPy's first
position, the middle one, is valid), with the results of the searches. -/
theorem searchsortedSorterByImpl?_eq (le : α → α → Bool) (x1 x2 : NDArray α)
    (sorter : NDArray Nat) (right : Bool) (hsz : sorter.toArray.size = x1.toArray.size) :
    searchsortedSorterByImpl? le x1 x2 sorter right =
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
  unfold searchsortedSorterByImpl?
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
        rw [numpySearch?_eq]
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

/-- The code of `searchsortedSorterBy?` computes `searchsortedSorterBy?`. -/
@[csimp] theorem searchsortedSorterBy?_eq_searchsortedSorterByImpl? :
    @searchsortedSorterBy? = @searchsortedSorterByImpl? := by
  funext α _ le x1 x2 sorter right
  by_cases hsz : sorter.toArray.size = x1.toArray.size
  · rw [searchsortedSorterByImpl?_eq le x1 x2 sorter right hsz]
    simp only [searchsortedSorterBy?, hsz, ne_eq, not_true_eq_false, ↓reduceIte, toList,
      Array.all_toList]
  · have hsz' : Storage.size sorter.buf ≠ Storage.size x1.buf := by
      rw [Storage.size_eq, Storage.size_eq]; exact hsz
    simp only [searchsortedSorterBy?, searchsortedSorterByImpl?, ne_eq, hsz, hsz',
      not_false_eq_true, ↓reduceIte]

/-- NumPy's `searchsorted(x1, x2, side, sorter)` in NumPy's ascending order, in which NaNs come last
(`searchsortedSorterBy?`). Returns `none` where NumPy raises: unless `x1` and `sorter` are
1-dimensional with the same length, or if the search reads an index of `sorter` out of range. -/
@[expose, specialize] def searchsortedSorter? [SortOrder α] (x1 x2 : NDArray α) (sorter : NDArray Nat)
    (right : Bool := false) : Option (NDArray Nat) :=
  if x1.ndim = 1 ∧ sorter.ndim = 1 then searchsortedSorterBy? SortOrder.le x1 x2 sorter right
  else none

/-- NumPy's `searchsorted` with a sorter, as `searchsortedSorter?`. Panics where NumPy raises. -/
@[specialize] def searchsortedSorter! [SortOrder α] (x1 x2 : NDArray α) (sorter : NDArray Nat)
    (right : Bool := false) : NDArray Nat :=
  getOrPanic (searchsortedSorter? x1 x2 sorter right)
    "searchsorted: x1 and sorter must be 1-dimensional with the same length, and the indices of sorter in range"

end NDArray

/-! ### Truth values -/

/-- NumPy's truth value of the entries of an array: an entry is nonzero when it is not `0` (for
floats, not `0.0` or `-0.0`; NaN is nonzero), or when it is `true`. -/
class Truthy (α : Type u) where
  /-- Whether an entry is nonzero. -/
  isNonzero : α → Bool

instance : Truthy Bool := ⟨id⟩
instance : Truthy Float := ⟨(· != 0)⟩
instance : Truthy Float32 := ⟨(· != 0)⟩
instance : Truthy Nat := ⟨(· != 0)⟩
instance : Truthy Int := ⟨(· != 0)⟩
instance : Truthy Int8 := ⟨(· != 0)⟩
instance : Truthy Int16 := ⟨(· != 0)⟩
instance : Truthy Int32 := ⟨(· != 0)⟩
instance : Truthy Int64 := ⟨(· != 0)⟩
instance : Truthy UInt8 := ⟨(· != 0)⟩
instance : Truthy UInt16 := ⟨(· != 0)⟩
instance : Truthy UInt32 := ⟨(· != 0)⟩
instance : Truthy UInt64 := ⟨(· != 0)⟩

/-! ### `nonzero` -/

namespace Storage

variable {α : Type u} [Storage α]

/-- The positions of the entries of `b` for which `p` holds, in increasing order. -/
@[specialize] def positions (p : α → Bool) (b : Buf α) : Array Nat :=
  ufold (size b) (fun i h acc => if p (get b i h) then acc.push i else acc) #[]

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- The multi-indices of the entries of `a` for which `p` holds, in row-major order
(`mem_nonzeroIndicesBy`, `pairwise_nonzeroIndicesBy`). -/
@[expose] def nonzeroIndicesBy (p : α → Bool) (a : NDArray α) : List (List Nat) :=
  (a.toList.zipIdx.filter (p ·.1)).map (unflattenIndex a.shape ·.2)

theorem mem_nonzeroIndicesBy (p : α → Bool) (a : NDArray α) {i : List Nat} :
    i ∈ nonzeroIndicesBy p a ↔ ∃ h : InBounds i a.shape, p a[i] = true := by
  simp only [nonzeroIndicesBy, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨x, k⟩, ⟨hmem, hp⟩, rfl⟩
    obtain ⟨hk, hx⟩ := List.mem_zipIdx' hmem
    have hk' : k < a.shape.size := by simpa using hk
    refine ⟨inBounds_unflattenIndex hk', ?_⟩
    rw [← getElem_toArray a k (by simpa using hk)]
    simp only [hx] at hp
    simpa [toList] using hp
  · rintro ⟨h, hp⟩
    refine ⟨(a.toList[flatIndex a.shape i]'(by simpa using flatIndex_lt h), flatIndex a.shape i),
      ⟨?_, ?_⟩, unflattenIndex_flatIndex h⟩
    · exact List.mem_iff_getElem.2 ⟨flatIndex a.shape i, by simpa using flatIndex_lt h, by simp⟩
    · simpa [toList, getElem_eq_toArray] using hp

/-- `ofArray s xs h`, which builds the array with a loop over `xs` (`ofArrayLoop_eq`). -/
@[expose, inline] def ofArrayLoop (s : Shape) (xs : Array α) (h : xs.size = s.size) : NDArray α :=
  ofArray s xs h

/-- The 1-dimensional array `xs.map f`. This is the specification; the code is `ofArrayMapImpl`,
which builds it with one loop (`ofArrayMap_eq_ofArrayMapImpl`). -/
@[expose] noncomputable def ofArrayMap {β : Type v} (f : β → α) (xs : Array β) : NDArray α :=
  ofArray1 (xs.map f)

/-- `ofArrayMap`, with one loop over `xs`. -/
@[inline] def ofArrayMapImpl {β : Type v} (f : β → α) (xs : Array β) : NDArray α :=
  ⟨[xs.size], Storage.ofFn xs.size fun i => f xs[i], by simp⟩

/-- The code of `ofArrayMap` computes `ofArrayMap`. -/
@[csimp] theorem ofArrayMap_eq_ofArrayMapImpl : @ofArrayMap = @ofArrayMapImpl := by
  funext α _ β f xs
  rw [ext_iff']
  refine ⟨by simp [ofArrayMap, ofArrayMapImpl, ofArray1], ?_⟩
  rw [ofArrayMap, ofArray1, toArray_ofArray]
  simp only [ofArrayMapImpl, toArray, Storage.toArray_ofFn]
  apply Array.ext (by simp)
  intro i h1 h2
  simp

/-- `positions` lists the positions of the entries for which `p` holds, in increasing order. -/
theorem toList_positions (p : α → Bool) (b : Storage.Buf α) :
    (Storage.positions p b).toList =
      ((Storage.toArray b).toList.zipIdx.filter (p ·.1)).map (·.2) := by
  unfold Storage.positions
  rw [ufold_eq_fold]
  have hs := Storage.size_eq b
  refine Nat.fold_induction (n := Storage.size b) _ #[]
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

/-- For each axis `d`, the 1-dimensional array of the coordinates along `d` of the entries of `a`
for which `p` holds, in row-major order (`nonzeroIndicesBy`). This is the specification; the code
is `nonzeroByImpl` (`nonzeroBy_eq_nonzeroByImpl`). -/
@[expose] noncomputable def nonzeroBy (p : α → Bool) (a : NDArray α) : List (NDArray Nat) :=
  (List.range a.ndim).map fun d => ofList1 ((nonzeroIndicesBy p a).map (·.getD d 0))

/-- `nonzeroBy`, from the positions of the entries for which `p` holds, computed once: the
coordinate along `d` of position `k` is `k / size (a.shape.drop (d + 1)) % a.shape[d]`. -/
@[specialize] def nonzeroByImpl (p : α → Bool) (a : NDArray α) : List (NDArray Nat) :=
  let pos := Storage.positions p a.buf
  (List.range a.ndim).map fun d =>
    let st := Shape.size (a.shape.drop (d + 1))
    let n := a.shape.getD d 0
    ofArrayMap (fun k => k / st % n) pos

/-- The array `d` of `nonzeroByImpl p a` lists the coordinates along axis `d` of the entries for
which `p` holds, in row-major order. -/
theorem getElem_nonzeroByImpl (p : α → Bool) (a : NDArray α) (d : Nat)
    (hd : d < (nonzeroByImpl p a).length) :
    (nonzeroByImpl p a)[d] = ofList1 ((nonzeroIndicesBy p a).map (·.getD d 0)) := by
  have hd' : d < a.shape.length := by simpa [nonzeroByImpl, ndim] using hd
  simp only [nonzeroByImpl, List.getElem_map, List.getElem_range, ofList1, ofArrayMap, ofArray1]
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

/-- The code of `nonzeroBy` computes `nonzeroBy`. -/
@[csimp] theorem nonzeroBy_eq_nonzeroByImpl : @nonzeroBy = @nonzeroByImpl := by
  funext α _ p a
  apply List.ext_getElem (by simp [nonzeroBy, nonzeroByImpl])
  intro d _ h2
  rw [getElem_nonzeroByImpl p a d h2]
  simp only [nonzeroBy, List.getElem_map, List.getElem_range]

/-- The coordinates of the nonzero entries of `a`, for each axis, as the array API's `nonzero`. -/
@[expose, specialize] def nonzero [Truthy α] (a : NDArray α) : List (NDArray Nat) :=
  nonzeroBy Truthy.isNonzero a

/-- `nonzero` as in NumPy, which rejects 0-dimensional arrays. -/
@[expose, specialize] def nonzero? [Truthy α] (a : NDArray α) : Option (List (NDArray Nat)) :=
  if a.ndim = 0 then none else some a.nonzero

/-- The number of entries for which `p` holds along the axes where the mask `m` is `true`. -/
@[expose, specialize]
def countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool := false) : NDArray Nat :=
  a.reduceFold (fun c x => if p x then c + 1 else c) 0 m hm keepdims

/-- `count_nonzero` as in the array API: the number of nonzero entries along the axes `axis` (all of
them if `none`). Returns `none` for an axis out of range or repeated. -/
@[expose, specialize] def countNonzero? [Truthy α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray Nat) :=
  match h : axisMask a.ndim axis with
  | some m => some (a.countNonzeroBy Truthy.isNonzero m (length_axisMask h) keepdims)
  | none => none

/-- `count_nonzero` as in the array API. Panics for an axis out of range or repeated. -/
@[specialize] def countNonzero! [Truthy α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray Nat :=
  getOrPanic (a.countNonzero? axis keepdims) "count_nonzero: invalid axes"

end NDArray

end Numeric
