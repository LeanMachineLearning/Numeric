/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# Kernel evaluation of indexing and assignment: the cases through other families' compositions

More `decide +kernel` checks of the indexing family (`NumericTests/DecideIndexing.lean`), for the
cases that go through `flatten`, `ravel`, `concat?`, `moveaxis?`, `permuteDims?` and
`broadcastTo?`: `take?` and `takeAlongAxis?` with no axis, `delete?`, `append?` and `insert?`.
-/

open Numeric

namespace NumericTests.DecideIndexingMore
def a23 : NDArray Int := NDArray.ofArray [2, 3] #[1, 2, 3, 4, 5, 6] rfl

-- `take(a23, [2, -3])` and `take_along_axis(a23, [5, 0], axis=None)`: of the flattened array.
example : a23.take? (NDArray.ofArray [2] #[2, -3] rfl) none =
    some (NDArray.ofArray [2] #[3, 4] rfl) := by decide +kernel
example : a23.takeAlongAxis? (NDArray.ofArray [2] #[5, 0] rfl) none =
    some (NDArray.ofArray [2] #[6, 1] rfl) := by decide +kernel
-- `delete(a23, [0, -1])`: of the flattened array.
example : a23.delete? [0, -1] = some (NDArray.ofArray [4] #[2, 3, 4, 5] rfl) := by decide +kernel
-- `append(a23, [[7, 8, 9]], axis=0)`.
example : a23.append? (NDArray.ofArray [1, 3] #[7, 8, 9] rfl) (some 0) =
    some (NDArray.ofArray [3, 3] #[1, 2, 3, 4, 5, 6, 7, 8, 9] rfl) := by decide +kernel
-- `insert(a23, 1, 0, axis=1)`, `insert(a23, [1, 1], [7, 8], axis=1)` and `insert(a23, 2, [7, 8])`.
example : a23.insert? (.scalar 1) (NDArray.ofArray [] #[0] rfl) (some 1) =
    some (NDArray.ofArray [2, 4] #[1, 0, 2, 3, 4, 0, 5, 6] rfl) := by decide +kernel
example : a23.insert? (.list [1, 1]) (NDArray.ofArray [2] #[7, 8] rfl) (some 1) =
    some (NDArray.ofArray [2, 5] #[1, 7, 8, 2, 3, 4, 7, 8, 5, 6] rfl) := by decide +kernel
example : a23.insert? (.scalar 2) (NDArray.ofArray [2] #[7, 8] rfl) =
    some (NDArray.ofArray [8] #[1, 2, 7, 8, 3, 4, 5, 6] rfl) := by decide +kernel
end NumericTests.DecideIndexingMore
