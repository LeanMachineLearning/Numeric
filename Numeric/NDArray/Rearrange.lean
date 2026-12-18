/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Index
public import Numeric.NDArray.Search
public import Numeric.NDArray.Sort
import all Numeric.NDArray.Sort
public import Numeric.NDArray.Rearrange.Impl
import all Numeric.NDArray.Rearrange.Impl

/-!
# `lexsort`, `resize` and `trim_zeros`

* `lexsort?` is NumPy's `lexsort(keys)` for 1-dimensional keys: the permutation that sorts the
  positions by the last key, then by the one before for equal last keys, and so on. It is computed as
  NumPy's stable sorts in turn: one stable sort by each key, from the first to the last
  (`lexsortOrder`, a specification whose code is `lexsortOrderImpl` in
  `Numeric.NDArray.Rearrange.Impl`).
* `resize?` is NumPy's `resize(a, new_shape)`: the entries of `a` in row-major order, repeated
  cyclically to fill the new shape (zeros if `a` is empty).
* `trimZeros?` is NumPy's `trim_zeros(filt, trim)` (without `axis`): the slice of the smallest
  box containing the nonzero entries, at the front (`f`), the back (`b`) or both; empty if all the
  entries are zero.
-/

public section

universe u

namespace Numeric

namespace NDArray

variable {α : Type u} [Storage α]

/-- The positions `0, …, n - 1` sorted stably by each key in turn, from the first to the last. This
is the specification, which sorts with `argsortListFuel`, which the kernel evaluates; the code is
`lexsortOrderImpl` (`lexsortOrder_eq_lexsortOrderImpl`). -/
@[expose] noncomputable def lexsortOrder [SortOrder α] (n : Nat) (keys : List (Array α)) :
    List Nat :=
  keys.foldl (fun order k => (argsortListFuel SortOrder.le (order.filterMap fun p => k[p]?)).map
    fun r => order.getD r 0) (List.range n)

omit [Storage α] in
/-- `lexsortStep` is the step of `lexsortOrder`, on arrays. -/
theorem toList_lexsortStep [SortOrder α] (order : Array Nat) (k : Array α) :
    (lexsortStep order k).toList = (argsortList SortOrder.le (order.toList.filterMap fun p => k[p]?)).map
      fun r => order.toList.getD r 0 := by
  have hperm := @Storage.toList_argsortLanes_one α (Storage.array α) SortOrder.le true
    (fun _ => SortOrder.isTotalPreorder_le)
    (order.filterMap fun p => k[p]?).size (order.filterMap fun p => k[p]?) (by simp; rfl)
  simp only [lexsortStep, Array.toList_map]
  erw [hperm]
  change List.map _ (argsortList SortOrder.le (order.filterMap fun p => k[p]?).toList) = _
  rw [Array.toList_filterMap]
  congr 1
  funext r
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- The code of `lexsortOrder` computes `lexsortOrder`. -/
@[csimp] theorem lexsortOrder_eq_lexsortOrderImpl : @lexsortOrder = @lexsortOrderImpl := by
  funext α _ n keys
  simp only [lexsortOrder, lexsortOrderImpl, argsortListFuel_eq]
  suffices h : ∀ o : Array Nat, (keys.foldl lexsortStep o).toList = keys.foldl (fun order k =>
      (argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map fun r => order.getD r 0) o.toList by
    rw [h, Array.toList_range]
  induction keys with
  | nil => intro o; rfl
  | cons k ks ih => intro o; rw [List.foldl_cons, List.foldl_cons, ih, toList_lexsortStep]

/-- NumPy's `lexsort(keys)` for 1-dimensional keys of the same length. `none` where NumPy raises:
no keys, or keys of different shapes. -/
@[expose] def lexsort? [SortOrder α] (keys : List (NDArray α)) : Option (NDArray Nat) :=
  match keys with
  | [] => none
  | k :: _ =>
    if keys.all (fun x => x.ndim == 1 && x.shape == k.shape) then
      let order := lexsortOrder (k.shape.getD 0 0) (keys.map (·.toArray))
      some (ofArray [order.length] order.toArray (by simp))
    else none

/-- NumPy's `resize(a, new_shape)`. -/
@[expose] def resize [Zero α] (a : NDArray α) (s : Shape) : NDArray α :=
  if h : a.shape.size = 0 then full s 0
  else
    ofArray s (Array.ofFn fun k : Fin s.size =>
      a.toArray[k.1 % a.shape.size]'(by
        rw [size_toArray]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h))) (by simp)

/-- The first and last positions, along each axis, of the nonzero entries of `a` (`none` if there
are none). -/
@[expose] def nonzeroBox [Truthy α] (a : NDArray α) : Option (List (Nat × Nat)) :=
  let idx := nonzeroIndicesBy Truthy.isNonzero a
  if idx.isEmpty then none
  else some ((List.range a.ndim).map fun d =>
    ((idx.map (·.getD d 0)).foldl min (idx.headD [] |>.getD d 0),
      (idx.map (·.getD d 0)).foldl max 0))

/-- NumPy's `trim_zeros(filt, trim)` on all the axes. `none` for another value of `trim`. -/
def trimZeros? [Truthy α] (a : NDArray α) (trim : String := "fb") : Option (NDArray α) :=
  let t := trim.toLower
  if !(t == "fb" || t == "bf" || t == "f" || t == "b") then none
  else if a.ndim = 0 then some a
  else
    let items : List IndexItem := match a.nonzeroBox with
      | none => (List.range a.ndim).map fun _ => .slice { start := some 0, stop := some 0 }
      | some box => box.map fun (lo, hi) =>
        .slice { start := if t.contains 'f' then some (lo : Int) else none,
                 stop := if t.contains 'b' then some ((hi : Int) + 1) else none }
    match a.index? items with
    | .ok r => some r
    | .error _ => none

end NDArray

end Numeric
