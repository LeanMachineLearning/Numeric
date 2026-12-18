/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Storage.Sort
public import Numeric.NDArray.Sort.Defs

/-!
# The code of the sorts

`mapLanesImpl`, `sortByImpl`, `argsortByImpl`, `sortImpl` and `argsortImpl` compute
`NDArray.mapLanes`, `NDArray.sortBy`, `NDArray.argsortBy`, `NDArray.sort` and `NDArray.argsort`
(`Numeric.NDArray.Sort`, where the `@[csimp]` theorems substitute them). `mapLanesImpl` computes each
lane once. The sorts do not build lists: `Storage.sortLanes` and `Storage.argsortLanes`
(`Numeric.Storage.Sort`) run the merge sort of `List.mergeSort` on the lanes of the buffer
(`sortLanesImpl`, `argsortLanesImpl`). NumPy's orders are total preorders (`SortOrder`), so
`sortImpl` and `argsortImpl` skip the merges of runs already in order.
-/

public section

universe u v

namespace Numeric

open Shape

/-- The size of a shape, split at an axis: the axes before it, the axis, and the axes after it. -/
theorem size_eq_lanes {s : Shape} {axis : Nat} (hax : axis < s.length) :
    s.size = size (s.take axis) * s.getD axis 0 * size (s.drop (axis + 1)) := by
  conv => lhs; rw [← List.take_append_drop axis s]
  rw [List.drop_eq_getElem_cons hax, size_append, size_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hax, Option.getD_some, Nat.mul_assoc]

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- `mapLanes`, computing each lane once: `f` of every lane is stored in an array of lanes. -/
def mapLanesImpl (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α)
    (axis : Nat) (hax : axis < a.ndim) : NDArray β :=
  let outer : Shape := a.shape.eraseIdx axis
  let lanes : Array (Array β) := Array.ofFn fun p : Fin outer.size =>
    (f (a.lane axis (unflattenIndex outer p))).toArray
  ofFn a.shape fun j hj =>
    have hp : flatIndex outer (j.eraseIdx axis) < lanes.size := by
      simpa [lanes] using flatIndex_lt (hj.eraseIdx axis)
    (lanes[flatIndex outer (j.eraseIdx axis)]'hp)[j.getD axis 0]'(by
      simp only [lanes, Array.getElem_ofFn, List.size_toArray, hf, outer,
        unflattenIndex_flatIndex (hj.eraseIdx axis)]
      exact getD_lt_length_lane a hax hj)

/-- Sorts every lane of `a` along `axis` on buffers: `Storage.sortLanes` runs the merge sort of
`List.mergeSort` on every lane, skipping the merges of runs already in order when `lawful`. -/
@[specialize]
def sortLanesImpl (le : α → α → Bool) (lawful : Bool) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : NDArray α :=
  have h := size_eq_lanes (s := a.shape) hax
  ⟨a.shape, Storage.sortLanes le lawful (Shape.size (a.shape.take axis)) (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) a.buf (by rw [a.size_buf, h]),
    by rw [Storage.size_sortLanes, a.size_buf]⟩

/-- The positions of the entries of every lane of `a` along `axis`, sorted on buffers by
`Storage.argsortLanes`, skipping the merges of runs already in order when `lawful`. -/
@[specialize]
def argsortLanesImpl (le : α → α → Bool) (lawful : Bool) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : NDArray Nat :=
  have h := size_eq_lanes (s := a.shape) hax
  ⟨a.shape, Storage.argsortLanes le lawful (Shape.size (a.shape.take axis)) (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) a.buf (by rw [a.size_buf, h]),
    by rw [Storage.size_argsortLanes, a.size_buf]⟩

/-- `sortBy` on buffers: `Storage.sortLanes` runs the merge sort of `List.mergeSort` on every lane,
with every merge, since `le` may be any comparison. -/
@[specialize]
def sortByImpl (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray α :=
  sortLanesImpl le false a axis hax

/-- `argsortBy` on buffers: `Storage.argsortLanes` sorts the positions of every lane with the merge
sort of `List.mergeSort`. -/
@[specialize]
def argsortByImpl (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) :
    NDArray Nat :=
  argsortLanesImpl le false a axis hax

/-- `sort` on buffers: NumPy's orders are total preorders, so the merges of runs already in order
are skipped, and sorted lanes take a linear time. -/
@[specialize]
def sortImpl [SortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool := false) : NDArray α :=
  if descending then sortLanesImpl SortOrder.ge true a axis hax
  else sortLanesImpl SortOrder.le true a axis hax

/-- `argsort` on buffers, skipping the merges of runs already in order, as `sortImpl`. -/
@[specialize]
def argsortImpl [SortOrder α] (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)
    (descending : Bool := false) : NDArray Nat :=
  if descending then argsortLanesImpl SortOrder.ge true a axis hax
  else argsortLanesImpl SortOrder.le true a axis hax

end NDArray

end Numeric
