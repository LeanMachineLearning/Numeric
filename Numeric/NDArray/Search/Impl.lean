/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic
public import Numeric.NDArray.Search.Defs

/-!
# The code of the searches

The twins of the specifications of `Numeric.NDArray.Search`, where the `@[csimp]` theorems
substitute them, and the buffer kernels they use. They read the buffers in place:

* `searchsortedByImpl` bisects the buffer of `x1` with `Storage.bisectBuf`;
* `searchsortedSorterByImpl?` runs NumPy's binary search with `searchLoop`, reading the entries of
  `x1` in the order of the sorter with `sortedEntryD`, when every index of the sorter is a position
  of `x1`; otherwise it runs `numpySearch?` (`Numeric.NDArray.Search.Defs`), which fails where NumPy
  raises;
* `nonzeroByImpl` finds the positions of the selected entries once (`Storage.positions`), then their
  coordinates along each axis, in arrays built by `ofArrayMapImpl`.
-/

public section

universe u v

namespace Numeric

/-! ### `searchsorted` -/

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

namespace NDArray

variable {α : Type u} [Storage α]

/-- `searchsortedBy`, bisecting the buffer of `x1` in place. -/
@[specialize] def searchsortedByImpl (le : α → α → Bool) (x1 x2 : NDArray α)
    (right : Bool := false) : NDArray Nat :=
  x2.map fun v =>
    if right then Storage.bisectBuf x1.buf (fun e => le e v) 0 _ (Nat.le_refl _)
    else Storage.bisectBuf x1.buf (fun e => !le v e) 0 _ (Nat.le_refl _)

end NDArray

/-! ### NumPy's binary search, and `searchsorted` with a sorter -/

section NumPySearch

variable {α : Type u}

/-- `searchLoop?` when every position can be read: the loop of the code of
`searchsortedSorterBy?` (`searchLoop?_eq_some`). -/
@[specialize] def searchLoop (get : Nat → α) (q : α → Bool) (base len : Nat) : Nat :=
  if len ≤ 1 then (if q (get base) then base + 1 else base)
  else
    let half := len / 2
    searchLoop get q (if q (get (base + half)) then base + half else base) (len - half)
termination_by len
decreasing_by lia

end NumPySearch

namespace NDArray

variable {α : Type u} [Storage α]

/-- The entry of `x1` at the position `sorter[i]`, for valid positions; `x0` otherwise. -/
@[inline] def sortedEntryD (x1 : NDArray α) (sorter : NDArray Nat) (x0 : α) (i : Nat) : α :=
  if h : i < Storage.size sorter.buf then
    let s := Storage.get sorter.buf i h
    if h' : s < Storage.size x1.buf then Storage.get x1.buf s h' else x0
  else x0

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

end NDArray

/-! ### `nonzero` -/

namespace Storage

variable {α : Type u} [Storage α]

/-- The positions of the entries of `b` for which `p` holds, in increasing order. -/
@[specialize] def positions (p : α → Bool) (b : Buf α) : Array Nat :=
  ufold (size b) (fun i h acc => if p (get b i h) then acc.push i else acc) #[]

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- `ofArrayMap`, with one loop over `xs`. -/
@[inline] def ofArrayMapImpl {β : Type v} (f : β → α) (xs : Array β) : NDArray α :=
  ⟨[xs.size], Storage.ofFn xs.size fun i => f xs[i], by simp⟩

/-- `nonzeroBy`, from the positions of the entries for which `p` holds, computed once: the
coordinate along `d` of position `k` is `k / size (a.shape.drop (d + 1)) % a.shape[d]`. -/
@[specialize] def nonzeroByImpl (p : α → Bool) (a : NDArray α) : List (NDArray Nat) :=
  let pos := Storage.positions p a.buf
  (List.range a.ndim).map fun d =>
    let st := Shape.size (a.shape.drop (d + 1))
    let n := a.shape.getD d 0
    ofArrayMapImpl (fun k => k / st % n) pos

end NDArray

end Numeric
