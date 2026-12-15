/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric

/-!
# Axioms of the main theorems

The main theorems depend only on Lean's three standard axioms: no `sorryAx`, no `Lean.ofReduceBool`
(evaluation by the compiler), no new axiom.
-/

/-- info: 'Numeric.NDArray.getElem_ofFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_ofFn

/-- info: 'Numeric.NDArray.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.ext

/-- info: 'Numeric.NDArray.getElem_zipWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_zipWith

/-- info: 'Numeric.NDArray.getElem_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_add

/-- info: 'Numeric.NDArray.getElem_broadcastTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_broadcastTo

/-- info: 'Numeric.NDArray.getElem_permuteDims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_permuteDims

/-- info: 'Numeric.NDArray.getElem_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_index

/-- info: 'Numeric.NDArray.getElem_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_reduce

/-- info: 'Numeric.NDArray.getElem_matmulCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_matmulCore

/-- info: 'Numeric.NDArray.getElem_tensordotCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_tensordotCore

/-- info: 'Numeric.NDArray.matmul?_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.matmul?_matrix

/-- info: 'Numeric.resolveIndex_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.resolveIndex_valid

/-- info: 'Numeric.NDArray.getElem_gatherAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.NDArray.getElem_gatherAffine

