/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Pairwise
public import Numeric.NDArray.Reduce
public import Numeric.Properties.NDArray.Reduce
import all Numeric.NDArray.Reduce

/-!
# Sums

NumPy's sums, in NumPy's order (`Numeric.Pairwise`, `python/PAIRWISE.md`): the entry at `j` is
`sumRuns L B` of the entries of the fiber of `j`, where `L = runLength m a.shape` is the length of
the runs along the last reduced axes, which NumPy sums pairwise, and `B` the size of NumPy's buffer
when it casts the entries. When the last axis of length other than `1` is kept, `L = 1` and the
entries are added one by one.

* `sum` sums the entries, without a cast: each run is one pairwise sum (`B = L`).
* `sumMap f` sums the entries converted by `f`, as NumPy's `sum` with a `dtype` other than that of
  the array, where `f` is the cast: NumPy converts the entries in a buffer, and sums the runs in
  pieces of `bufferSize` entries.

## Computation

`sum` and `sumMap` are specifications, with the fibers as lists. Their code, `sumImpl` and
`sumMapImpl`, reduces with `reduceRuns`, which sums the contiguous fibers of a block of trailing
axes in the buffer of `a` with `Storage.sumRunsRange`; the `@[csimp]` theorems `sum_eq_sumImpl`
and `sumMap_eq_sumMapImpl` substitute them in compiled code, from `reduceRuns_eq`
(`Numeric.Properties.NDArray.Reduce`). The other functions of this file, and the modules that import it,
call the specifications.
-/

public section

universe u v

namespace Numeric

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- Reduces with `φ m` the axes `axis` (all of them if `none`), where `m` is the mask of the axes:
`reduceAxes` with a function of the fiber that depends on the reduced axes. Panics if an axis is
out of range or repeated. -/
@[expose, specialize] def reduceAxesMask (φ : List Bool → NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduce (φ m) m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-! ### Specifications and their code -/

/-- The sum of the entries along the axes `axis` (all of them if `none`), in NumPy's order: the entry
at `j` is `sumRuns L L` of the entries of the fiber of `j` (`getElem_sum`), where
`L = runLength m a.shape`. The runs of `L` consecutive entries of the fiber, along the last reduced
axes, are summed pairwise (`pairwiseSum`) and their sums added in order to `0`; when the last axis of
length other than `1` is kept (`L = 1`), the entries are added one by one, in row-major order. As in
NumPy, the sum of `[-0.0]` is `0.0`. For an associative and commutative addition, it is the sum of
the entries in any order (`sum_eq_reduceAxes_foldl`). Panics if an axis is out of range or repeated.

This is the specification: the code is `sumImpl` (`sum_eq_sumImpl`). -/
@[expose] noncomputable def sum [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  a.reduceAxesMask (fun m x => sumRuns (runLength m a.shape) (runLength m a.shape) x.toList) axis
    keepdims

/-- The code of `sum` (`sum_eq_sumImpl`). -/
@[specialize] def sumImpl [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceRuns id none m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The code of `sum` computes `sum`. -/
@[csimp] theorem sum_eq_sumImpl : @sum = @sumImpl := by
  funext α _ _ _ _ a axis keepdims
  unfold sum sumImpl reduceAxesMask
  split
  · rw [reduceRuns_eq id (by simp)]
    simp
  · rfl

/-- The sum of the entries converted by `f`, along the axes `axis` (all of them if `none`), in
NumPy's order with a cast: as `sum`, but NumPy converts the entries in a buffer of `bufferSize`
entries, so that each run of `L = runLength m a.shape` entries is cut into pieces of
`bufferSize` entries, summed pairwise: the entry at `j` is `sumRuns L bufferSize` of the
converted entries of the fiber of `j` (`getElem_sumMap`). It is `(a.map f).sum` when the runs have
at most `bufferSize` entries (`sumMap_eq_sum_map`). This is NumPy's `sum` with a `dtype` other than
that of `a`, where `f` is the cast to the `dtype`. Panics if an axis is out of range or repeated.

This is the specification: the code is `sumMapImpl` (`sumMap_eq_sumMapImpl`). -/
@[expose] noncomputable def sumMap [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  a.reduceAxesMask (fun m x => sumRuns (runLength m a.shape) bufferSize (x.toList.map f)) axis
    keepdims

/-- The code of `sumMap` (`sumMap_eq_sumMapImpl`). -/
@[specialize] def sumMapImpl [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceRuns f (some bufferSize) m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The code of `sumMap` computes `sumMap`. -/
@[csimp] theorem sumMap_eq_sumMapImpl : @sumMap = @sumMapImpl := by
  funext α β _ _ _ _ _ f a axis keepdims
  unfold sumMap sumMapImpl reduceAxesMask
  split
  · rw [reduceRuns_eq f (by simp [bufferSize])]
    rfl
  · rfl

/-! ### Callers -/

/-- `sum`, or `none` if an axis is out of range or repeated. -/
@[expose, specialize] def sum? [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  match axisMask a.ndim axis with
  | some _ => some (a.sum axis keepdims)
  | none => none

/-- `sumMap`, or `none` if an axis is out of range or repeated. -/
@[expose, specialize] def sumMap? [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match axisMask a.ndim axis with
  | some _ => some (a.sumMap f axis keepdims)
  | none => none

end NDArray

end Numeric
