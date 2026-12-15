/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Shape
public import Numeric.Storage
public import Numeric.NDArray.Basic
public import Numeric.NDArray.Broadcast
public import Numeric.NDArray.Manipulation
public import Numeric.NDArray.Reduce
public import Numeric.NDArray.Linalg
public import Numeric.NDArray.Index
public import Numeric.NDArray.Join
public import Numeric.NDArray.Sort
public import Numeric.NDArray.Search
public import Numeric.NDArray.Set
public import Numeric.NDArray.AdvancedIndex
public import Numeric.DType
public import Numeric.IO.Npy

/-!
# Numeric

Numeric aims to be Lean's NumPy: n-dimensional arrays with the operations of the Python array API
standard, each with theorems that say what it computes. This library is Mathlib-free. Its
correspondence with Mathlib lives in NumericTheory.

See `PLAN.md` for the plan.
-/
