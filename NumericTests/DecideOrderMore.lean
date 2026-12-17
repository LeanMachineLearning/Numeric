/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import Numeric

/-!
# Kernel evaluation of order, sets and quantiles: the cases through `flatten` and `zipWith?`

More `decide +kernel` checks of the order family (`NumericTests/DecideOrder.lean`), for the cases
that go through `flatten` (no axis, 0-dimensional arrays) and `zipWith?` (`isclose?`, `allclose?`,
`arrayEquiv`), and the medians and quantiles on an integer model.
-/

open Numeric

namespace NumericTests.DecideOrderMore

def a23 : NDArray Int := NDArray.ofArray [2, 3] #[3, 1, 2, 1, 3, 1] rfl

-- `axis=None`: the flattened array.
example : a23.sort? none = some (NDArray.ofArray [6] #[1, 1, 1, 2, 3, 3] rfl) := by decide +kernel
example : a23.argsort? none true = some (NDArray.ofArray [6] #[0, 4, 2, 1, 3, 5] rfl) := by
  decide +kernel

-- NumPy's `argsort` treats a 0-dimensional array as having one entry; `sort` rejects it.
example : (NDArray.scalar (5 : Int)).argsort? = some (NDArray.ofArray [1] #[0] rfl) := by
  decide +kernel
example : (NDArray.scalar (5 : Int)).sort? = none := by decide +kernel

instance intQuantileOps : QuantileOps Int Int where
  mean1 x := x
  mean2 x y := (x + y) / 2
  ofEntry x := x
  nan := -1
  isNaN _ := false
  lerp a b t := if t ≥ 0.5 then b else a

example : a23.median? (β := Int) = some (NDArray.scalar 1) := by decide +kernel
example : a23.median? (β := Int) (some [1]) = some (NDArray.ofArray [2] #[2, 1] rfl) := by
  decide +kernel
example : a23.median? (β := Int) (some [0]) true = some (NDArray.ofArray [1, 3] #[2, 2, 1] rfl) := by
  decide +kernel
example : a23.median? (β := Int) (some [2]) = none := by decide +kernel
example : a23.quantile? (β := Int) 1 (some [1]) = some (NDArray.ofArray [2] #[3, 3] rfl) := by
  decide +kernel
example : a23.percentile? (β := Int) 100 (some [1]) = some (NDArray.ofArray [2] #[3, 3] rfl) := by
  decide +kernel
example : a23.quantile? (β := Int) 2 = none := by decide +kernel
example : (NDArray.ofArray [0, 2] #[] rfl : NDArray Int).quantile? (β := Int) 1 (some [0]) = none := by
  decide +kernel
example : a23.nanmedian? (β := Int) (some [1]) = some (NDArray.ofArray [2] #[2, 1] rfl) := by
  decide +kernel
example : (NDArray.ofArray [0, 2] #[] rfl : NDArray Int).nanmedian? (β := Int) (some [0]) =
    some (NDArray.ofArray [2] #[-1, -1] rfl) := by decide +kernel
example : a23.nanquantile? (β := Int) 1 (some [-1]) = some (NDArray.ofArray [2] #[3, 3] rfl) := by
  decide +kernel
example : a23.nanpercentile? (β := Int) 100 = some (NDArray.scalar 3) := by decide +kernel

instance : IscloseType Int Float := ⟨Float.ofInt⟩
instance : HasNaN Int := ⟨fun _ => false⟩

example : NDArray.isclose? a23 (NDArray.ofArray [3] #[3, 1, 1] rfl) =
    some (NDArray.ofArray [2, 3] #[true, true, false, false, false, true] rfl) := by decide +kernel
example : NDArray.isclose? a23 (NDArray.ofArray [2] #[3, 1] rfl) = none := by decide +kernel
example : NDArray.allclose? a23 a23 = some true := by decide +kernel
example : NDArray.arrayEquiv a23 (NDArray.ofArray [1, 3] #[3, 1, 2] rfl) = false := by decide +kernel
example : NDArray.arrayEquiv (NDArray.ofArray [2, 2] #[(1 : Int), 2, 1, 2] rfl)
    (NDArray.ofArray [2] #[1, 2] rfl) = true := by decide +kernel

end NumericTests.DecideOrderMore
