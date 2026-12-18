/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Storage.Unique
public import Numeric.NDArray.Sort
public import Numeric.NDArray.Search
public import Numeric.NDArray.Set.Defs

/-!
# The code of the set functions

The twins of the specifications of `Numeric.NDArray.Set`, where the `@[csimp]` theorems substitute
them. The unique values are computed on buffers by the kernels of `Numeric.Storage.Unique`:
`Storage.uniqueBuf` sorts the entries with their positions and gives the four results of
`unique_all` at once, and `Storage.uniqueValuesBuf` gives the unique values and their numbers of
occurrences. `isinByImpl` reads the buffer of `x2` in place with `Storage.anyFrom`; `isinImpl`, for
NumPy's order, sorts `x2` and bisects it.
-/

public section

universe u

namespace Numeric

/-! ### Unique values of an array -/

namespace NDArray

variable {α : Type u} [Storage α] [BEq α] (le : α → α → Bool) (a : NDArray α)

/-- `uniqueValuesBy` on buffers: `Storage.uniqueValuesBuf` sorts the entries and splits them into
runs. -/
@[specialize] def uniqueValuesByImpl : NDArray α :=
  let u := Storage.uniqueValuesBuf le false a.buf
  ⟨[Storage.size u.1], u.1, by simp⟩

/-- `uniqueIndicesBy` on buffers, with `Storage.uniqueBuf`. -/
@[specialize] def uniqueIndicesByImpl : NDArray Nat :=
  let u := Storage.uniqueBuf le false a.buf
  ⟨[u.indices.size], u.indices, by simp; rfl⟩

/-- `uniqueCountsBy` on buffers, with `Storage.uniqueValuesBuf`. -/
@[specialize] def uniqueCountsByImpl : NDArray Nat :=
  let u := Storage.uniqueValuesBuf le false a.buf
  ⟨[u.2.size], u.2, by simp; rfl⟩

/-- `uniqueInverseBy` on buffers, with `Storage.uniqueBuf`. -/
@[specialize] def uniqueInverseByImpl : NDArray Nat :=
  let u := Storage.uniqueBuf le false a.buf
  ⟨a.shape, u.inverse, by rw [← a.size_buf]; exact u.size_inverse⟩

/-- `uniqueAll` on buffers: one call of `Storage.uniqueBuf` gives the four results. -/
@[specialize] def uniqueAllImpl [SortOrder α] : UniqueAll α :=
  let u := Storage.uniqueBuf SortOrder.le true a.buf
  { values := ⟨[Storage.size u.values], u.values, by simp⟩
    indices := ⟨[u.indices.size], u.indices, by simp; rfl⟩
    inverseIndices := ⟨a.shape, u.inverse, by rw [← a.size_buf]; exact u.size_inverse⟩
    counts := ⟨[u.counts.size], u.counts, by simp; rfl⟩ }

/-- `uniqueCounts` on buffers: one call of `Storage.uniqueValuesBuf` gives both results. -/
@[specialize] def uniqueCountsImpl [SortOrder α] : NDArray α × NDArray Nat :=
  let u := Storage.uniqueValuesBuf SortOrder.le true a.buf
  (⟨[Storage.size u.1], u.1, by simp⟩, ⟨[u.2.size], u.2, by simp; rfl⟩)

end NDArray

/-! ### `isin` -/

namespace Storage

variable {α : Type u} [Storage α]

/-- Whether `f` holds for some entry of `b` at a position from `i` on, read in place. -/
@[specialize] def anyFrom (b : Buf α) (f : α → Bool) (i : Nat) : Bool :=
  if h : i < size b then f (get b i h) || anyFrom b f (i + 1) else false
termination_by size b - i

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- `isin` with NumPy's order: the entries of `x2` are sorted once (`Storage.sortLanes`), and each
entry `x` of `x1` is compared with the first sorted entry not below it, found by bisection
(`Storage.bisectBuf`): `x` is `==` to an entry of `x2` exactly when it is `==` to that one
(`LawfulSortBEq`). This takes a time `(n₁ + n₂) log n₂` instead of `n₁ n₂`. Against at most 32
entries, the code compares each entry of `x1` with those of `x2` in turn, which is faster. -/
@[specialize] def isinImpl [BEq α] [SortOrder α] [LawfulSortBEq α] (x1 x2 : NDArray α)
    (invert : Bool := false) : NDArray Bool :=
  let n := Storage.size x2.buf
  if n ≤ 32 then x1.map fun x => Storage.anyFrom x2.buf (x == ·) 0 != invert
  else
    let s := Storage.sortLanes SortOrder.le true 1 n 1 x2.buf (by simp [n])
    have hs : n ≤ Storage.size s := by rw [Storage.size_sortLanes]; exact Nat.le_refl _
    x1.map fun x =>
      let p := Storage.bisectBuf s (fun e => !SortOrder.le x e) 0 n hs
      (if h : p < Storage.size s then x == Storage.get s p h else false) != invert

/-- `isinBy`, reading the buffer of `x2` in place. -/
@[specialize] def isinByImpl (eq : α → α → Bool) (x1 x2 : NDArray α) (invert : Bool := false) :
    NDArray Bool :=
  x1.map fun x => Storage.anyFrom x2.buf (eq x ·) 0 != invert

end NDArray

end Numeric
