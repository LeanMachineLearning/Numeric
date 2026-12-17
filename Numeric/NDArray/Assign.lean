/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search
public import Numeric.NDArray.Index
public import Numeric.DType
import all Numeric.NDArray.Search
import all Numeric.NDArray.Index

/-!
# `put`, `place` and `ix_`

* `put?` is NumPy's `put(a, ind, v, mode)`: for each `r`, the entry of `a` at the flat position
  `ind[r]` becomes `v[r mod |v|]`, in order (a later write wins). The positions are checked
  (`raise`: negative positions count from the end), taken modulo the size (`wrap`), or clamped to
  `[0, n - 1]` (`clip`: a negative position becomes `0`), by `putPosition`.
* `place?` is NumPy's `place(arr, mask, vals)`: the entries where the mask is true become the values
  in order, cycling through `vals`.
* `ixShape` is the shape of the `k`-th array of NumPy's `ix_(…)` with `m` arrays: `n` on the axis `k`
  and `1` on the others (`AnyNDArray.ix?`).
-/

public section

universe u

namespace Numeric

/-- The modes of `put`. -/
inductive PutMode where
  | raise | wrap | clip
deriving DecidableEq, Repr

/-- The flat position of `put` for the position `i` in an array of `n > 0` entries, or `none` where
NumPy raises. -/
@[expose] def putPosition (mode : PutMode) (n : Nat) (i : Int) : Option Nat :=
  match mode with
  | .raise => if -(n : Int) ≤ i ∧ i < n then some (if i < 0 then i + n else i).toNat else none
  | .wrap => some (i % n).toNat
  | .clip => some (if i < 0 then 0 else min i.toNat (n - 1))

/-- The shape of the `k`-th of the `m` arrays of `ix_`, for an array of length `n`. -/
@[expose] def ixShape (m k n : Nat) : Shape :=
  List.replicate k 1 ++ n :: List.replicate (m - k - 1) 1

theorem size_ixShape (m k n : Nat) : Shape.size (ixShape m k n) = Shape.size [n] := by
  simp [ixShape, Shape.size_append]

/-- Writes the values `vs` (cycled) at the flat positions `ps` of the buffer `xs`, in order. -/
@[expose] def writeCyclic {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α) : Array α :=
  ps.zipIdx.foldl (fun acc (p, r) => if h : 0 < vs.size then acc.set! p (vs[r % vs.size]'(
    Nat.mod_lt _ h)) else acc) xs

theorem size_writeCyclic {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α) :
    (writeCyclic xs ps vs).size = xs.size := by
  unfold writeCyclic
  generalize ps.zipIdx = l
  induction l generalizing xs with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split <;> simp

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `put(a, ind, v, mode)`. `none` where NumPy raises: positions in an empty array, or a
position out of range in the mode `raise` (not checked when there are no values, as in NumPy). -/
@[expose] def put? (a : NDArray α) (ind : List Int) (v : NDArray α) (mode : PutMode := .raise) :
    Option (NDArray α) :=
  if ind.isEmpty then some a
  else if a.toArray.size = 0 then none
  else if v.toArray.size = 0 then some a
  else
    match ind.mapM (putPosition mode a.toArray.size) with
    | none => none
    | some ps => some (ofArray a.shape (writeCyclic a.toArray ps v.toArray)
      (by rw [size_writeCyclic, size_toArray]))

/-- NumPy's `place(arr, mask, vals)`. `none` where NumPy raises: a mask of another size, or no values
for a nonempty selection. -/
@[expose] def place? (a : NDArray α) (mask : NDArray Bool) (vals : NDArray α) :
    Option (NDArray α) :=
  if mask.toArray.size ≠ a.toArray.size then none
  else
    let ps := (List.range mask.toArray.size).filter fun p => mask.toArray.getD p false
    if !ps.isEmpty && vals.toArray.size = 0 then none
    else some (ofArray a.shape (writeCyclic a.toArray ps vals.toArray)
      (by rw [size_writeCyclic, size_toArray]))

end NDArray

namespace AnyNDArray

theorem shape_eq_single {s : Shape} (h : s.length = 1) : s = [s.getD 0 0] := by
  match s, h with
  | [n], _ => rfl

/-- The `k`-th of the `m` arrays of `ix_`. -/
def ixOne (m k : Nat) : AnyNDArray → Option AnyNDArray
  | ⟨.bool, x⟩ =>
    if x.ndim ≠ 1 then none
    else
      let pos := ((List.range x.toArray.size).filter fun p => x.toArray.getD p false).map
        fun p => Int64.ofNat p
      let y : NDArray Int64 := NDArray.ofArray [pos.length] pos.toArray (by simp)
      some ⟨.int64, y.reshape (ixShape m k pos.length) (by rw [size_ixShape]; rfl)⟩
  | ⟨dt, x⟩ =>
    if h : x.ndim = 1 then
      some ⟨dt, x.reshape (ixShape m k (x.shape.getD 0 0)) (by
        rw [size_ixShape]
        exact congrArg Shape.size (shape_eq_single h).symm)⟩
    else none

/-- NumPy's `ix_(*args)`: the `k`-th array, 1-dimensional, reshaped to `ixShape`; a Boolean array is
first replaced by the positions of its true entries (as `int64`). `none` where NumPy raises: an array
that is not 1-dimensional. -/
def ix? (args : List AnyNDArray) : Option (List AnyNDArray) :=
  args.zipIdx.mapM fun (a, k) => ixOne args.length k a

end AnyNDArray

end Numeric
