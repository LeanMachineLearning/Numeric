/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Dims
public import Numeric.NDArray.Split
public import Numeric.NDArray.Sort
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Join
import all Numeric.NDArray.Dims
import all Numeric.NDArray.Index
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Sort

/-!
# The code of `delete`'s and `insert`'s positions

The twins of helpers of `Numeric.NDArray.Edit`, where `@[csimp]` theorems substitute them:

* `deleteKeepImpl` computes `deleteKeep` (`deleteKeep_eq_deleteKeepImpl`): the deleted positions
  are marked once in a table (`deleteMarks`) instead of searching the list of positions for each
  position.
* `insertTableImpl` computes `NDArray.insertTable` (`insertTable_eq_insertTableImpl`): the last
  inserted value at each position is read from a table (`lastIdxTable`), whether the positions are
  distinct is decided once, and the result is built in an array, in time linear in the length of
  the axis instead of quadratic.
* `insertPositionsImpl` computes `NDArray.insertPositions` (`insertPositions_eq_insertPositionsImpl`)
  with the sort of core (`argsortList`, `List.mergeSort`).
-/

public section

namespace Numeric

theorem foldl_push_intCast : ∀ (keep : List Nat) (acc : Array Int),
    keep.foldl (fun (acc : Array Int) (p : Nat) => acc.push (p : Int)) acc =
      acc ++ (keep.map fun (p : Nat) => (p : Int)).toArray
  | [], acc => by simp
  | p :: keep, acc => by
    rw [List.foldl_cons, foldl_push_intCast keep]
    simp

/-- The code of `keepIndices`: the positions are pushed to the buffer in one pass over the list. -/
def keepIndicesImpl (keep : List Nat) : NDArray Int :=
  ⟨[keep.length], keep.foldl (fun (acc : Array Int) (p : Nat) => acc.push (p : Int))
    (Array.emptyWithCapacity keep.length), by
      change (keep.foldl (fun (acc : Array Int) (p : Nat) => acc.push (p : Int))
        (Array.emptyWithCapacity keep.length)).size = _
      rw [foldl_push_intCast]; simp [Shape.size]⟩

theorem toArray_keepIndicesImpl (keep : List Nat) :
    (keepIndicesImpl keep).toArray = (keep.map fun (p : Nat) => (p : Int)).toArray := by
  change keep.foldl (fun (acc : Array Int) (p : Nat) => acc.push (p : Int))
    (Array.emptyWithCapacity keep.length) = _
  rw [foldl_push_intCast]
  simp

theorem shape_keepIndicesImpl (keep : List Nat) : (keepIndicesImpl keep).shape = [keep.length] := by
  rfl

/-- The table of the positions `p < n` deleted by `delete`: `true` at the positions
`wrapIndex n i` of the integers `i` of `obj`. -/
def deleteMarks (n : Nat) (obj : List Int) : Array Bool :=
  obj.foldl (fun m i => if h : wrapIndex n i < m.size then m.set (wrapIndex n i) true h else m)
    (Array.replicate n false)

theorem size_foldl_deleteMarks (n : Nat) : ∀ (obj : List Int) (m : Array Bool),
    (obj.foldl (fun m i => if h : wrapIndex n i < m.size then m.set (wrapIndex n i) true h else m)
      m).size = m.size
  | [], _ => rfl
  | i :: obj, m => by
    rw [List.foldl_cons, size_foldl_deleteMarks n obj]
    split <;> simp

theorem getD_foldl_deleteMarks (n p : Nat) : ∀ (obj : List Int) (m : Array Bool), p < m.size →
    (obj.foldl (fun m i => if h : wrapIndex n i < m.size then m.set (wrapIndex n i) true h else m)
      m).getD p false = (m.getD p false || obj.any fun i => wrapIndex n i == p)
  | [], _, _ => by simp
  | i :: obj, m, hp => by
    rw [List.foldl_cons, getD_foldl_deleteMarks n p obj _ (by split <;> simp [hp])]
    simp only [List.any_cons]
    split
    · rename_i h
      by_cases hw : wrapIndex n i = p
      · subst hw; simp [Array.getD_eq_getD_getElem?, h]
      · have hw' : (wrapIndex n i == p) = false := by simpa using hw
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, hw, hw']
    · rename_i h
      have hw : (wrapIndex n i == p) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact h hp
      simp [hw]

theorem getD_deleteMarks {n p : Nat} (obj : List Int) (hp : p < n) :
    (deleteMarks n obj).getD p false = obj.any fun i => wrapIndex n i == p := by
  rw [deleteMarks, getD_foldl_deleteMarks n p obj _ (by simpa using hp)]
  simp [Array.getD_eq_getD_getElem?, hp]

/-- The code of `deleteKeep`: the positions that are not marked in `deleteMarks`. -/
def deleteKeepImpl (n : Nat) (obj : List Int) : List Nat :=
  let m := deleteMarks n obj
  (List.range n).filter fun p => !m.getD p false

namespace NDArray

/-- The step of `lastIdxTable`: records that `x` is at position `acc.2` of the list. -/
@[inline] def lastIdxStep (acc : Array (Option Nat) × Nat) (x : Nat) : Array (Option Nat) × Nat :=
  (if h : x < acc.1.size then acc.1.set x (some acc.2) h else acc.1, acc.2 + 1)

/-- The table of the last position in `pos` of each `p < M`: `some r` for the last `r` with
`pos[r] = p`, `none` if `p` is not in `pos`. -/
def lastIdxTable (M : Nat) (pos : List Nat) : Array (Option Nat) :=
  (pos.foldl lastIdxStep (Array.replicate M none, 0)).1

/-- A step of `insertTableImpl`: the source of position `p`, read from the table `last`. -/
@[inline] def insertTableStep (N : Nat) (last : Array (Option Nat)) (nodup : Bool) (p : Nat)
    (acc : Array Nat × Nat) : Array Nat × Nat :=
  match last.getD p none with
  | some r => (acc.1.push (N + r), acc.2)
  | none => (acc.1.push (if nodup then acc.2 else 0), acc.2 + 1)

/-- The loop of `insertTableImpl`, over the `M` positions of the result. It is a function of its
own, so that `nodup` is computed once by the caller: specializing `ufold` inside
`insertTableImpl` would copy the computation of `nodup` into the loop. -/
@[noinline] def insertTableLoop (N : Nat) (last : Array (Option Nat)) (nodup : Bool) (M : Nat) :
    Array Nat × Nat :=
  ufold M (fun p _ acc => insertTableStep N last nodup p acc) (Array.emptyWithCapacity M, 0)

/-- The code of `insertTable`: the last inserted value at each position is read from the table
`lastIdxTable`, and the result is built in an array. -/
def insertTableImpl (N : Nat) (pos : List Nat) : List Nat :=
  (insertTableLoop N (lastIdxTable (N + pos.length) pos) (decide pos.Nodup) (N + pos.length)).1.toList

/-- `insertPositions`, with the sort of core (`argsortList`, `List.mergeSort`). -/
def insertPositionsImpl (N : Nat) (is : List Int) : Option (List Nat) :=
  let adj := is.map fun (i : Int) => if i < 0 then i + (N : Int) else i
  let order := argsortList (fun x y => decide (x ≤ y)) adj
  let newN : Int := N + is.length
  let pos := (List.range is.length).map fun j => adj.getD j 0 + (order.idxOf j : Int)
  let pos := pos.map fun p => if p < 0 then p + newN else p
  if pos.all (fun p => 0 ≤ p && p < newN) then some (pos.map Int.toNat) else none

end NDArray

end Numeric
