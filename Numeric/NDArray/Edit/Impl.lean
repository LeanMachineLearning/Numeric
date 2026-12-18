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
# The code of `insert`'s positions

`insertPositionsImpl` computes `NDArray.insertPositions` (`Numeric.NDArray.Edit`, where the
`@[csimp]` theorem `insertPositions_eq_insertPositionsImpl` substitutes it) with the sort of core
(`argsortList`, `List.mergeSort`).
-/

public section

namespace Numeric

namespace NDArray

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
