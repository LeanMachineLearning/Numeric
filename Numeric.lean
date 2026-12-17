/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.ForLean.List
public import Numeric.ForLean.Array
public import Numeric.ForLean.Fold
public import Numeric.ForLean.Float
public import Numeric.Shape
public import Numeric.Storage
public import Numeric.Storage.Sort
public import Numeric.Storage.Unique
public import Numeric.Storage.Matmul
public import Numeric.NDArray.Basic
public import Numeric.NDArray.Broadcast
public import Numeric.NDArray.Manipulation
public import Numeric.Storage.Reduce
public import Numeric.NDArray.Fiber
public import Numeric.NDArray.Reduce
public import Numeric.Pairwise
public import Numeric.NDArray.Sum
public import Numeric.NDArray.Linalg
public import Numeric.NDArray.Contraction
public import Numeric.NDArray.Index
public import Numeric.Complex
public import Numeric.NDArray.Elementwise
public import Numeric.NDArray.Scan
public import Numeric.NDArray.Statistics
public import Numeric.Scalar.Complex
public import Numeric.Scalar.Float
public import Numeric.Scalar.Ops
public import Numeric.NDArray.Join
public import Numeric.NDArray.Sort
public import Numeric.NDArray.Search
public import Numeric.NDArray.Set
public import Numeric.NDArray.AdvancedIndex
public import Numeric.NDArray.Creation
public import Numeric.NDArray.Utility
public import Numeric.NDArray.MultiIndex
public import Numeric.NDArray.Split
public import Numeric.NDArray.Dims
public import Numeric.NDArray.Diagonal
public import Numeric.NDArray.Quantile
public import Numeric.NDArray.Pad
public import Numeric.NDArray.Compare
public import Numeric.NDArray.Edit
public import Numeric.NDArray.NanStats
public import Numeric.NDArray.Histogram
public import Numeric.NDArray.Products
public import Numeric.NDArray.Rearrange
public import Numeric.NDArray.Assign
public import Numeric.DType
public import Numeric.Promotion
public import Numeric.Cast
public import Numeric.AnyArith
public import Numeric.AnyReduce
public import Numeric.IO.Npy
public import Numeric.Format
public import Numeric.Notation
public import Numeric.Spec.AnyArith
public import Numeric.Spec.AnyReduce
public import Numeric.Spec.Cast
public import Numeric.Spec.Complex
public import Numeric.Spec.DType
public import Numeric.Spec.FloatOrder
public import Numeric.Spec.NDArray.AdvancedIndex
public import Numeric.Spec.NDArray.MultiIndex
public import Numeric.Spec.NDArray.Split
public import Numeric.Spec.NDArray.Dims
public import Numeric.Spec.NDArray.Diagonal
public import Numeric.Spec.NDArray.Quantile
public import Numeric.Spec.NDArray.Pad
public import Numeric.Spec.NDArray.Compare
public import Numeric.Spec.NDArray.Edit
public import Numeric.Spec.NDArray.NanStats
public import Numeric.Spec.NDArray.Histogram
public import Numeric.Spec.NDArray.Products
public import Numeric.Spec.NDArray.Contraction
public import Numeric.Spec.NDArray.Rearrange
public import Numeric.Spec.NDArray.Assign
public import Numeric.Spec.NDArray.Affine
public import Numeric.Spec.NDArray.Basic
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.Spec.NDArray.Creation
public import Numeric.Spec.NDArray.Elementwise
public import Numeric.Spec.NDArray.Index
public import Numeric.Spec.NDArray.Join
public import Numeric.Spec.NDArray.Linalg
public import Numeric.Spec.NDArray.Manipulation
public import Numeric.Spec.Storage.Reduce
public import Numeric.Spec.NDArray.Fiber
public import Numeric.Spec.NDArray.Reduce
public import Numeric.Spec.Pairwise
public import Numeric.Spec.NDArray.Sum
public import Numeric.Spec.NDArray.Search
public import Numeric.Spec.NDArray.Set
public import Numeric.Spec.NDArray.Sort
public import Numeric.Spec.NDArray.Scan
public import Numeric.Spec.NDArray.Statistics
public import Numeric.Spec.NDArray.Utility
public import Numeric.Spec.Promotion
public import Numeric.Spec.Shape
public import Numeric.Spec.Storage
public import Numeric.Spec.Storage.Sort
public import Numeric.Spec.Storage.Unique
public import Numeric.Spec.Storage.Matmul

/-!
# Numeric

Numeric aims to be Lean's NumPy: n-dimensional arrays with the operations of the Python array API
standard, each with theorems that say what it computes. This library is Mathlib-free. Its
correspondence with Mathlib lives in NumericTheory.

See `PLAN.md` for the plan.
-/
