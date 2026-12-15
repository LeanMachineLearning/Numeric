import Numeric.Shape
import Numeric.Storage
import Numeric.NDArray.Basic
import Numeric.NDArray.Broadcast
import Numeric.NDArray.Manipulation
import Numeric.NDArray.Reduce
import Numeric.NDArray.Linalg
import Numeric.NDArray.Index
import Numeric.DType
import Numeric.IO.Npy

/-!
# Numeric

Numeric aims to be Lean's NumPy: n-dimensional arrays with the operations of the Python array API
standard, each with theorems that say what it computes. This library is Mathlib-free. Its
correspondence with Mathlib lives in NumericTheory.

See `PLAN.md` for the plan.
-/
