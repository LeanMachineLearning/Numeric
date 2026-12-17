/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sort
public import Numeric.Spec.NDArray.Sort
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

/-- The positions at which the entries of `x2` would be inserted in `x1`, sorted for the comparison
`le`, to keep it sorted: before the first entry not below them (`right = false`, NumPy's
`side='left'`) or after the last entry not above them (`right = true`). The entries of `x1` are
taken in row-major order. When `x1` is not sorted, the result is that of the bisection, which need
not be NumPy's: NumPy 2.5.5 probes `x1` with a branchless search, which `numpySearch?` reproduces
and `searchsortedSorterBy?` follows. -/
@[specialize] def searchsortedBy (le : α → α → Bool) (x1 x2 : NDArray α) (right : Bool := false) :
    NDArray Nat :=
  x2.map fun v =>
    if right then Storage.bisectBuf x1.buf (fun e => le e v) 0 _ (Nat.le_refl _)
    else Storage.bisectBuf x1.buf (fun e => !le v e) 0 _ (Nat.le_refl _)

variable (le : α → α → Bool) (x1 x2 : NDArray α) (right : Bool)

/-- `searchsorted` in NumPy's ascending order, in which NaNs come last. -/
@[specialize]
def searchsorted [SortOrder α] (x1 x2 : NDArray α) (right : Bool := false) : NDArray Nat :=
  searchsortedBy SortOrder.le x1 x2 right

/-- `searchsorted` as in the array API: `x1` must be 1-dimensional, as NumPy requires. -/
@[specialize]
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

/-- NumPy's binary search for a key among `n` entries, where `q e` says that the entry `e` comes
before the key: `0` without entries, otherwise `searchLoop?` from the candidates `[0, n]`. It
fails if it reads a position where `get` is `none`. -/
@[expose] def numpySearch? (n : Nat) (get : Nat → Option α) (q : α → Bool) : Option Nat :=
  if n = 0 then some 0 else searchLoop? get q 0 n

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

end NumPySearch

namespace NDArray

variable {α : Type u} [Storage α]

/-- The entry of `x1` at the position `sorter[i]`, for valid positions; `x0` otherwise. -/
@[inline] def sortedEntryD (x1 : NDArray α) (sorter : NDArray Nat) (x0 : α) (i : Nat) : α :=
  if h : i < Storage.size sorter.buf then
    let s := Storage.get sorter.buf i h
    if h' : s < Storage.size x1.buf then Storage.get x1.buf s h' else x0
  else x0

/-- NumPy's `searchsorted(x1, x2, side, sorter)`, for the comparison `le`: the positions at which
the entries of `x2` would be inserted in the entries of `x1` taken in the order of `sorter` (the
entry at position `i` is `x1[sorter[i]]`, the entries of `x1` being in row-major order). Each entry is
found by NumPy's binary search (`numpySearch?`, `getElem_searchsortedSorterBy?`): before the first
entry not below it (`right = false`, NumPy's `side='left'`) or after the last entry not above it
(`right = true`). When the entries are sorted in this order, this is the number of entries before
the key (`searchsortedSorterBy?_eq_countP`), as for `searchsortedBy`; otherwise it is NumPy's result.

Returns `none` where NumPy raises: if `sorter` and `x1` have different numbers of entries, or if the
search reads an index of `sorter` that is not a position of `x1`. NumPy reads the middle position
of the sorter even when `x2` is empty. -/
@[specialize] def searchsortedSorterBy? (le : α → α → Bool) (x1 x2 : NDArray α)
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

/-- NumPy's `searchsorted(x1, x2, side, sorter)` in NumPy's ascending order, in which NaNs come last
(`searchsortedSorterBy?`). Returns `none` where NumPy raises: unless `x1` and `sorter` are
1-dimensional with the same length, or if the search reads an index of `sorter` out of range. -/
@[specialize] def searchsortedSorter? [SortOrder α] (x1 x2 : NDArray α) (sorter : NDArray Nat)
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

/-- `ofArray s xs h`, built with a loop over `xs` instead of a multi-index per entry
(`ofArrayLoop_eq`). -/
@[inline] def ofArrayLoop (s : Shape) (xs : Array α) (h : xs.size = s.size) : NDArray α :=
  ⟨s, Storage.ofFn xs.size fun i => xs[i], by rw [Storage.size_ofFn, h]⟩

/-- The 1-dimensional array `(xs.map f)`, built with one loop (`ofArrayMap_eq`). -/
@[inline] def ofArrayMap {β : Type v} (f : β → α) (xs : Array β) : NDArray α :=
  ⟨[xs.size], Storage.ofFn xs.size fun i => f xs[i], by simp⟩

/-- For each axis `d`, the 1-dimensional array of the coordinates along `d` of the entries of `a`
for which `p` holds, in row-major order. The positions of these entries are computed once; the
coordinate along `d` of position `k` is `k / size (a.shape.drop (d + 1)) % a.shape[d]`. -/
@[specialize] def nonzeroBy (p : α → Bool) (a : NDArray α) : List (NDArray Nat) :=
  let pos := Storage.positions p a.buf
  (List.range a.ndim).map fun d =>
    let st := Shape.size (a.shape.drop (d + 1))
    let n := a.shape.getD d 0
    ofArrayMap (fun k => k / st % n) pos

/-- The coordinates of the nonzero entries of `a`, for each axis, as the array API's `nonzero`. -/
@[specialize] def nonzero [Truthy α] (a : NDArray α) : List (NDArray Nat) :=
  nonzeroBy Truthy.isNonzero a

/-- `nonzero` as in NumPy, which rejects 0-dimensional arrays. -/
@[specialize] def nonzero? [Truthy α] (a : NDArray α) : Option (List (NDArray Nat)) :=
  if a.ndim = 0 then none else some a.nonzero

/-- The number of entries for which `p` holds along the axes where the mask `m` is `true`. -/
@[specialize]
def countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool := false) : NDArray Nat :=
  a.reduceFold (fun c x => if p x then c + 1 else c) 0 m hm keepdims

/-- `count_nonzero` as in the array API: the number of nonzero entries along the axes `axis` (all of
them if `none`). Returns `none` for an axis out of range or repeated. -/
@[specialize] def countNonzero? [Truthy α] (a : NDArray α) (axis : Option (List Int) := none)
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
