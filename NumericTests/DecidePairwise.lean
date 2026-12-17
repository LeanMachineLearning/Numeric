/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# The kernel evaluates the specifications of the sums

`NDArray.sum` and `NDArray.sumMap` are specifications, with `@[csimp]` twins: the kernel evaluates
them by `decide +kernel`, on small arrays of integers. The pairwise order does not change integer
sums: the checks compare with the left fold.
-/

open Numeric

/-- A matrix of shape `[3, 20]`: its rows are blocks (8 to 128 entries) and the array has more than
128 entries, so that `sum` splits it. -/
def m : NDArray Int := NDArray.ofFn [3, 20] fun j _ => (j.getD 0 0 : Int) * 20 + j.getD 1 0 - 25

example : (m.sum (some [1])).toList = [-310, 90, 490] := by decide +kernel
example : (m.sum (some [0])).toList = (List.range 20).map fun k : Nat => 3 * (k : Int) - 15 := by
  decide +kernel
example : m.sum.toList = [270] := by decide +kernel
example : (m.sumMap (fun x => x * 2) (some [0, 1]) true).toList = [540] := by decide +kernel
example : (NDArray.ofFn [130] fun j _ => (j.getD 0 0 : Nat)).sum.toList = [8385] := by
  decide +kernel
