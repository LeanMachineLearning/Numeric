/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric

/-! # Small checks of the core operations -/

open Numeric

def a : NDArray Float := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl
def v : NDArray Float := NDArray.ofArray [3] #[10, 20, 30] rfl

#guard (a + v).toList == [11, 22, 33, 14, 25, 36]
#guard (a * 2).toList == [2, 4, 6, 8, 10, 12]
#guard a.transpose.shape == [3, 2] && a.transpose.toList == [1, 4, 2, 5, 3, 6]
#guard (a.sum (some [0])).toList == [5, 7, 9]
#guard (a.sum (some [1]) true).shape == [2, 1]
#guard (a.matmul a.transpose).toList == [14, 32, 32, 77]
#guard (a.matmul v).toList == [140, 320]
#guard (a.index! [.int (-1), .slice { step := some (-1) }]).toList == [6, 5, 4]
#guard ((a.reshape? [3, -1]).map (·.shape)) == some [3, 2]
#guard a[[1, 2]]! == 6
#guard a[[2, 0]]? == none

-- The indexing syntax.
#guard (a⟦1⟧).toList == [4, 5, 6]
#guard (a⟦-1, ::-1⟧).toList == [6, 5, 4]
#guard (a⟦:, 1:⟧).toList == [2, 3, 5, 6]
#guard (a⟦..., 0⟧).toList == [1, 4]
#guard (a⟦newaxis, :, 0:3:2⟧).shape == [1, 2, 2]
#guard (a⟦0, 1⟧).shape == []
