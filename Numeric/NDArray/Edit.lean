/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Dims
public import Numeric.NDArray.Split
public import Numeric.NDArray.Sort
public import Numeric.NDArray.Edit.Impl
import all Numeric.NDArray.Edit.Impl
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Join
import all Numeric.NDArray.Dims
import all Numeric.NDArray.Index
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Sort

/-!
# `append`, `delete` and `insert`

* `append?` is NumPy's `append(a, values, axis)`: `concat?` of the two arrays along `axis`, or of
  the two flattened arrays if `axis` is `none`.
* `delete?` is NumPy's `delete(a, obj, axis)` for a list of integer positions (negative positions
  count from the end, repeated positions are deleted once): the `take` of the positions that remain
  (`deleteKeep`), in increasing order. `deleteMask?` deletes the positions where a Boolean mask is
  true. Without an axis, both work on the flattened array.
* `insert?` is NumPy's `insert(a, obj, values, axis)`: the values are placed at the positions
  `insertPositions` of the axis of the result, the entries of `a` filling the other positions in
  order (`insertTable`); the result is a `take` of the concatenation of `a` and the values broadcast
  to their block (`insertAssemble`). A scalar position, or a list of one position, inserts a block of
  values (for a scalar position, after moving the first axis of the values to `axis`, as NumPy does);
  a longer list inserts one value at each position, shifted by its rank in a stable sort of the
  positions, as NumPy does.
-/

public section

universe u

namespace Numeric

/-- The positions `p < n` that are not among the positions `obj` (negative positions count from
the end). This is the specification; the code is `deleteKeepImpl` (`deleteKeep_eq_deleteKeepImpl`),
which marks the deleted positions in a table once. -/
@[expose] noncomputable def deleteKeep (n : Nat) (obj : List Int) : List Nat :=
  (List.range n).filter fun p => !obj.any fun i => wrapIndex n i == p

/-- The code of `deleteKeep` computes `deleteKeep`. -/
@[csimp] theorem deleteKeep_eq_deleteKeepImpl : @deleteKeep = @deleteKeepImpl := by
  funext n obj
  simp only [deleteKeep, deleteKeepImpl]
  apply List.filter_congr
  intro p hp
  rw [getD_deleteMarks obj (List.mem_range.1 hp)]

/-- The positions `p < n` where the mask is false. -/
@[expose] def maskKeep (mask : List Bool) : List Nat :=
  (List.range mask.length).filter fun p => !mask.getD p false

/-- The positions of `keep` as an index array. This is the specification; the code is
`keepIndicesImpl` (`keepIndices_eq_keepIndicesImpl`), which builds the buffer in one pass. -/
@[expose] noncomputable def keepIndices (keep : List Nat) : NDArray Int :=
  NDArray.ofArray [keep.length] (keep.map fun (p : Nat) => (p : Int)).toArray (by simp)

/-- The code of `keepIndices` computes `keepIndices`. -/
@[csimp] theorem keepIndices_eq_keepIndicesImpl : @keepIndices = @keepIndicesImpl := by
  funext keep
  exact NDArray.ext_iff'.2 ⟨(shape_keepIndicesImpl keep).symm,
    by rw [toArray_keepIndicesImpl, keepIndices, NDArray.toArray_ofArray]⟩

theorem keepIndices_valid {keep : List Nat} {n : Nat} (h : ∀ p ∈ keep, p < n) :
    IndicesIn (keepIndices keep) n := by
  intro x hx
  simp only [keepIndices, NDArray.toList, NDArray.toArray_ofArray, List.toList_toArray,
    List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have : p < n := h p hp
  constructor <;> lia

theorem lt_of_mem_deleteKeep {n : Nat} {obj : List Int} : ∀ p ∈ deleteKeep n obj, p < n := by
  intro p hp
  simp only [deleteKeep, List.mem_filter, List.mem_range] at hp
  exact hp.1

theorem lt_of_mem_maskKeep {mask : List Bool} : ∀ p ∈ maskKeep mask, p < mask.length := by
  intro p hp
  simp only [maskKeep, List.mem_filter, List.mem_range] at hp
  exact hp.1

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `append(a, values, axis)`. -/
@[expose] def append? (a v : NDArray α) (axis : Option Int := none) : Option (NDArray α) :=
  match axis with
  | none => concat? [a.ravel, v.ravel] (some 0)
  | some ax => concat? [a, v] (some ax)

/-- The array and the axis on which `delete` works: `a` and the normalized `axis`, or the flattened
`a` and `0` if `axis` is `none`. -/
@[expose] def deleteTarget (a : NDArray α) (axis : Option Int) :
    Option ((b : NDArray α) × {k : Nat // k < b.ndim}) :=
  match axis with
  | none => some ⟨a.ravel, 0, by simp [ravel, flatten, reshape, ndim]⟩
  | some ax =>
    match h : normalizeAxis a.ndim ax with
    | some k => some ⟨a, k, normalizeAxis_lt h⟩
    | none => none

/-- NumPy's `delete(a, obj, axis)` for a list of integer positions. `none` where NumPy raises: an
invalid axis, or a position out of range. -/
@[expose] def delete? (a : NDArray α) (obj : List Int) (axis : Option Int := none) :
    Option (NDArray α) := do
  let ⟨b, k, hk⟩ ← a.deleteTarget axis
  let n := b.shape.getD k 0
  if obj.all fun i => -(n : Int) ≤ i && i < n then
    some (b.take (keepIndices (deleteKeep n obj)) k hk (keepIndices_valid lt_of_mem_deleteKeep))
  else none

/-- NumPy's `delete(a, mask, axis)` for a Boolean mask of the length of the axis. -/
@[expose] def deleteMask? (a : NDArray α) (mask : List Bool) (axis : Option Int := none) :
    Option (NDArray α) := do
  let ⟨b, k, hk⟩ ← a.deleteTarget axis
  if h : mask.length = b.shape.getD k 0 then
    some (b.take (keepIndices (maskKeep mask)) k hk (keepIndices_valid (h ▸ lt_of_mem_maskKeep)))
  else none

/-- The positions of `insert`: one position (`.scalar`) or a list of positions (`.list`). -/
inductive InsertIndex where
  | scalar (i : Int)
  | list (is : List Int)

/-- The last position of `p` in `pos`. -/
@[expose] def lastIdxOf? (p : Nat) (pos : List Nat) : Option Nat :=
  ((pos.zipIdx.filter (·.1 == p)).getLast?).map (·.2)

/-- A step of `insertTable`: the source of position `p`, and the number of entries of `a` used. When
positions coincide, NumPy writes the last value there, and fills the other positions with the only
entry of `a` (it broadcasts `a`, which then has one entry along the axis). -/
@[expose] def insertStep (N : Nat) (pos : List Nat) (acc : List Nat × Nat) (p : Nat) :
    List Nat × Nat :=
  match lastIdxOf? p pos with
  | some r => (acc.1 ++ [N + r], acc.2)
  | none => (acc.1 ++ [if pos.Nodup then acc.2 else 0], acc.2 + 1)

/-- The position of the axis of the result from which each of its positions comes: `N + r` for the
`r`-th inserted value, the next entry of `a` otherwise (`N` entries of `a`, `pos` the positions of
the inserted values). This is the specification; the code is `insertTableImpl`
(`insertTable_eq_insertTableImpl`), linear in `N` instead of quadratic. -/
@[expose] noncomputable def insertTable (N : Nat) (pos : List Nat) : List Nat :=
  ((List.range (N + pos.length)).foldl (insertStep N pos) ([], 0)).1

theorem _root_.Numeric.lastIdxOf?_append_singleton (p x : Nat) (l : List Nat) :
    NDArray.lastIdxOf? p (l ++ [x]) = if x = p then some l.length else NDArray.lastIdxOf? p l := by
  unfold NDArray.lastIdxOf?
  rw [List.zipIdx_append]
  by_cases hx : x = p
  · simp [hx, List.filter_append]
  · simp [hx, List.filter_append]

/-- The table `lastIdxTable` gives the last position of each `p < M` in `pos`. -/
theorem foldl_lastIdxStep (M : Nat) (pos : List Nat) :
    (pos.foldl lastIdxStep (Array.replicate M none, 0)).1.size = M ∧
      (pos.foldl lastIdxStep (Array.replicate M none, 0)).2 = pos.length ∧
      ∀ p < M, (pos.foldl lastIdxStep (Array.replicate M none, 0)).1.getD p none =
        lastIdxOf? p pos := by
  obtain ⟨m, rfl⟩ : ∃ m : List Nat, pos = m.reverse := ⟨pos.reverse, by simp⟩
  induction m with
  | nil =>
    refine ⟨by simp, by simp, fun p hp => ?_⟩
    simp [lastIdxOf?, Array.getD_eq_getD_getElem?, hp]
  | cons x m ih =>
    rw [List.reverse_cons]
    generalize m.reverse = l at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_⟩
    · simp only [lastIdxStep]; split <;> simp [h1]
    · simp [lastIdxStep, h2]
    · intro p hp
      rw [lastIdxOf?_append_singleton, ← h3 p hp]
      simp only [lastIdxStep]
      split
      · by_cases hx : x = p
        · subst hx; simp [Array.getD_eq_getD_getElem?, h2]
        · simp [Array.getD_eq_getD_getElem?, hx]
      · rename_i h
        have hx : x ≠ p := by intro e; subst e; rw [h1] at h; exact h hp
        simp [hx]

theorem foldl_insertTableStep (N : Nat) (pos : List Nat) (last : Array (Option Nat))
    (hlast : ∀ p < N + pos.length, last.getD p none = lastIdxOf? p pos) (init : Array Nat) :
    ∀ m ≤ N + pos.length,
      (Nat.fold m (fun p _ acc => insertTableStep N last (decide pos.Nodup) p acc) (init, 0)).1.toList =
        init.toList ++ ((List.range m).foldl (insertStep N pos) ([], 0)).1 ∧
      (Nat.fold m (fun p _ acc => insertTableStep N last (decide pos.Nodup) p acc) (init, 0)).2 =
        ((List.range m).foldl (insertStep N pos) ([], 0)).2
  | 0, _ => by simp
  | m + 1, hm => by
    obtain ⟨ih1, ih2⟩ := foldl_insertTableStep N pos last hlast init m (by lia)
    rw [Nat.fold_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize Nat.fold m (fun p _ acc => insertTableStep N last (decide pos.Nodup) p acc)
      (init, 0) = F at ih1 ih2 ⊢
    generalize List.foldl (insertStep N pos) ([], 0) (List.range m) = G at ih1 ih2 ⊢
    obtain ⟨arr, c⟩ := F
    obtain ⟨l, c'⟩ := G
    simp only at ih1 ih2
    subst ih2
    simp only [insertTableStep, insertStep, hlast m (by lia)]
    cases lastIdxOf? m pos <;> simp [ih1]

/-- The code of `insertTable` computes `insertTable`. -/
@[csimp] theorem insertTable_eq_insertTableImpl : @insertTable = @insertTableImpl := by
  funext N pos
  obtain ⟨-, -, h3⟩ := foldl_lastIdxStep (N + pos.length) pos
  simp only [insertTable, insertTableImpl, insertTableLoop, ufold_eq_fold]
  rw [(foldl_insertTableStep N pos (lastIdxTable (N + pos.length) pos)
    (fun p hp => by unfold lastIdxTable; exact h3 p hp) _ _ (Nat.le_refl _)).1]
  simp

/-- Assembles `insert`: the `take` along `k` of the concatenation of `arr` and the block `V`. -/
@[expose] def insertAssemble (arr V : NDArray α) (k : Nat) (pos : List Nat) :
    Option (NDArray α) := do
  let c ← concat? [arr, V] (some (k : Int))
  let tab := insertTable (arr.shape.getD k 0) pos
  let ind := keepIndices tab
  if hk : k < c.ndim then
    if h : IndicesIn ind (c.shape.getD k 0) then some (c.take ind k hk h) else none
  else none

/-- The values of `insert` broadcast to their block, as NumPy's assignment broadcasts: extra leading
axes of length `1` are removed first. -/
@[expose] def insertValues (v : NDArray α) (block : Shape) : Option (NDArray α) :=
  (v.reshape (stripOnes v.shape block.length) (size_stripOnes _ _)).broadcastTo? block

/-- The positions of the values of `insert` along an axis of length `N`, for a list of positions:
negative positions count from the end, then each position is shifted by its rank in the stable sort
of the positions; negative results count from the end of the result. `none` if a position is out of
range. This is the specification, with the sort written `argsortListFuel`, which the kernel
evaluates; the code is `insertPositionsImpl` (`Numeric.NDArray.Edit.Impl`,
`insertPositions_eq_insertPositionsImpl`). -/
@[expose] noncomputable def insertPositions (N : Nat) (is : List Int) : Option (List Nat) :=
  let adj := is.map fun (i : Int) => if i < 0 then i + (N : Int) else i
  let order := argsortListFuel (fun x y => decide (x ≤ y)) adj
  let newN : Int := N + is.length
  let pos := (List.range is.length).map fun j => adj.getD j 0 + (order.idxOf j : Int)
  let pos := pos.map fun p => if p < 0 then p + newN else p
  if pos.all (fun p => 0 ≤ p && p < newN) then some (pos.map Int.toNat) else none

/-- The code of `insertPositions` computes `insertPositions`. -/
@[csimp] theorem insertPositions_eq_insertPositionsImpl :
    @insertPositions = @insertPositionsImpl := by
  funext N is
  simp only [insertPositions, insertPositionsImpl, argsortListFuel_eq]

/-- NumPy's `insert(a, obj, values, axis)`. `none` where NumPy raises: an invalid axis, a position
out of range, or values that do not broadcast to their block. -/
@[expose] def insert? (a : NDArray α) (obj : InsertIndex) (v : NDArray α)
    (axis : Option Int := none) : Option (NDArray α) := do
  let ⟨arr, k, _⟩ ← a.deleteTarget axis
  let N := arr.shape.getD k 0
  let single : Option (Int × Bool) := match obj with
    | .scalar i => some (i, true)
    | .list [i] => some (i, false)
    | .list _ => none
  match single with
  | some (i, isScalar) =>
    if i < -(N : Int) ∨ i > N then none
    else
      let idx := (if i < 0 then i + N else i).toNat
      let v1 := v.reshape (padLeft v.shape arr.ndim) (size_padLeft _ _)
      let v2 ← if isScalar then v1.moveaxis? 0 k else some v1
      let numnew := v2.shape.getD k 0
      let V ← insertValues v2 (arr.shape.set k numnew)
      insertAssemble arr V k ((List.range numnew).map (idx + ·))
  | none =>
    match obj with
    | .list is =>
      match insertPositions N is with
      | none => none
      | some pos =>
        -- Coinciding positions leave more positions to `a` than it has entries: NumPy then
        -- broadcasts `a`, which must have one entry along the axis.
        if !pos.Nodup && N != 1 then none
        else
          let V ← insertValues v (arr.shape.set k is.length)
          insertAssemble arr V k pos
    | .scalar _ => none

end NDArray

end Numeric
