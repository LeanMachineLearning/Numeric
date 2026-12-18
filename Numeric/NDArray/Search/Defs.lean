/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

/-!
# NumPy's binary search

NumPy 2.5.5 searches for each key by halving an interval of candidates `[base, base + len]` that
contains its insertion position: it compares the key with the entry at `base + len / 2` (`base` moves
there if that entry comes before the key), keeps `len - len / 2` candidates, and stops at
`len = 1` with a last comparison with the entry at `base` (`argbinsearch` in
`numpy/_core/src/npysort/binsearch.cpp`). With a sorter, the entry at position `i` is
`x1[sorter[i]]` (`sortedEntry?`), and NumPy raises when the search reads an index of the sorter out
of range, but only then. `numpySearch?` is this search, `none` when it reads an invalid position; on
sorted entries it finds the number of entries before the key, as `bisect` does
(`numpySearch?_eq_countP`).

The specification `NDArray.searchsortedSorterBy?` (`Numeric.NDArray.Search`) and its code
`NDArray.searchsortedSorterByImpl?` (`Numeric.NDArray.Search.Impl`) both use `numpySearch?` and
`sortedEntry?`.
-/

public section

universe u

namespace Numeric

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

/-- The entry of `xs` at the position `sorter[i]`, or `none` if `i` or `sorter[i]` is out of range:
the entries of `xs` in the order of a sorter. -/
@[expose] def sortedEntry? (xs : Array α) (sorter : Array Nat) (i : Nat) : Option α :=
  match sorter[i]? with
  | some s => xs[s]?
  | none => none

end NumPySearch

end Numeric
