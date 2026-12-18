/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search
public import Numeric.NDArray.Index
public import Numeric.DType
public import Numeric.NDArray.Assign.Defs
public import Numeric.NDArray.Assign.Impl
public import Numeric.Properties.NDArray.Assign.Impl
import all Numeric.NDArray.Search
import all Numeric.NDArray.Index
import all Numeric.NDArray.Assign.Impl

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

`put?` and `place?` are specifications: they convert the array to an `Array` and write into it with
`writeCyclic` (`Numeric.NDArray.Assign.Defs`). Their code is in `@[csimp]` twins
(`Numeric.NDArray.Assign.Impl`), which write into the buffer of the array.
-/

public section

universe u

namespace Numeric

/-- The shape of the `k`-th of the `m` arrays of `ix_`, for an array of length `n`. -/
@[expose] def ixShape (m k n : Nat) : Shape :=
  List.replicate k 1 ++ n :: List.replicate (m - k - 1) 1

theorem size_ixShape (m k n : Nat) : Shape.size (ixShape m k n) = Shape.size [n] := by
  simp [ixShape, Shape.size_append]

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `put(a, ind, v, mode)`. `none` where NumPy raises: positions in an empty array, or a
position out of range in the mode `raise` (not checked when there are no values, as in NumPy). This
is the specification; the code is `putImpl?` (`put?_eq_putImpl?`). -/
@[expose] noncomputable def put? (a : NDArray α) (ind : List Int) (v : NDArray α)
    (mode : PutMode := .raise) : Option (NDArray α) :=
  if ind.isEmpty then some a
  else if a.toArray.size = 0 then none
  else if v.toArray.size = 0 then some a
  else
    match ind.mapM (putPosition mode a.toArray.size) with
    | none => none
    | some ps => some (ofArray a.shape (writeCyclic a.toArray ps v.toArray)
      (by rw [size_writeCyclic, size_toArray]))

/-- NumPy's `place(arr, mask, vals)`. `none` where NumPy raises: a mask of another size, or no values
for a nonempty selection. This is the specification; the code is `placeImpl?`
(`place?_eq_placeImpl?`). -/
@[expose] noncomputable def place? (a : NDArray α) (mask : NDArray Bool) (vals : NDArray α) :
    Option (NDArray α) :=
  if mask.toArray.size ≠ a.toArray.size then none
  else
    let ps := (List.range mask.toArray.size).filter fun p => mask.toArray.getD p false
    if !ps.isEmpty && vals.toArray.size = 0 then none
    else some (ofArray a.shape (writeCyclic a.toArray ps vals.toArray)
      (by rw [size_writeCyclic, size_toArray]))

/-- The code of `put?` computes `put?`. -/
@[csimp] theorem put?_eq_putImpl? : @put? = @putImpl? := by
  funext α _ a ind v mode
  unfold put? putImpl?
  simp only [size_toArray]
  split
  · rfl
  split
  · rfl
  by_cases hv : v.shape.size = 0
  · simp only [hv, ↓reduceIte, ↓reduceDIte]
  · simp only [hv, ↓reduceIte, ↓reduceDIte]
    have e := Storage.putLoop_map mode a.shape.size v.buf ind 0 0 (by rw [v.size_buf]; lia)
      (by simp) a.buf a.size_buf
    revert e
    generalize Storage.putLoop mode a.shape.size v.buf ind 0 (by rw [v.size_buf]; lia) a.buf
      a.size_buf = o
    cases ind.mapM (putPosition mode a.shape.size) with
    | none => cases o <;> simp
    | some ps =>
      cases o with
      | none => simp
      | some c =>
        simp only [Option.map_some, Option.some.injEq]
        intro e
        refine ext_iff'.2 ⟨rfl, ?_⟩
        rw [toArray_ofArray, writeCyclic_eq_writeCyclicFrom]
        exact e.symm

/-- The code of `place?` computes `place?`. -/
@[csimp] theorem place?_eq_placeImpl? : @place? = @placeImpl? := by
  funext α _ a mask vals
  unfold place? placeImpl?
  simp only [size_toArray]
  by_cases hm : mask.shape.size = a.shape.size
  · have hmb : Storage.size mask.buf = mask.shape.size := mask.size_buf
    have hps := Storage.anyTrue_eq mask.buf
    rw [hmb, hm] at hps
    simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte]
    by_cases hv : vals.shape.size = 0
    · simp only [hv, ↓reduceDIte, decide_true, Bool.and_true]
      rw [show Storage.anyTrue mask.buf = !(List.filter (fun p => mask.toArray.getD p false)
        (List.range a.shape.size)).isEmpty from hps]
      split
      · rfl
      · congr 1
        refine ext_iff'.2 ⟨rfl, ?_⟩
        rw [toArray_ofArray, writeCyclic_eq_writeCyclicFrom,
          writeCyclicFrom_of_size_eq_zero _ _ _ _ (by rw [size_toArray, hv])]
    · simp only [hv, ↓reduceDIte, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      refine ext_iff'.2 ⟨rfl, ?_⟩
      rw [toArray_ofArray, writeCyclic_eq_writeCyclicFrom]
      show _ = Storage.toArray (Storage.placeLoop ..)
      rw [Storage.toArray_placeLoop (k := 0) (hk := by simp), Nat.sub_zero, ← List.range_eq_range']
      rfl
  · simp [hm]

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
