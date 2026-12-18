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
public import Numeric.ForLean.ByteArray
public import Numeric.Shape
public import Numeric.Storage
public import Numeric.Storage.Sort
public import Numeric.Storage.Unique
public import Numeric.Storage.Matmul
public import Numeric.NDArray.Basic.Defs
public import Numeric.NDArray.Basic.Impl
public import Numeric.NDArray.Basic
public import Numeric.NDArray.Broadcast.Defs
public import Numeric.NDArray.Broadcast.Impl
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
public import Numeric.NDArray.Elementwise.Defs
public import Numeric.NDArray.Elementwise.Impl
public import Numeric.NDArray.Elementwise
public import Numeric.NDArray.Scan
public import Numeric.NDArray.Statistics
public import Numeric.Scalar.Complex
public import Numeric.Scalar.Float
public import Numeric.Scalar.Float.Impl
public import Numeric.Scalar.Ops
public import Numeric.Scalar.Ops.Impl
public import Numeric.NDArray.Join
public import Numeric.NDArray.Sort
public import Numeric.NDArray.Search
public import Numeric.NDArray.Set
public import Numeric.NDArray.AdvancedIndex
public import Numeric.NDArray.Creation
public import Numeric.NDArray.Utility.Impl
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
public import Numeric.AnyCast.Impl
public import Numeric.AnyCast
public import Numeric.AnyArith.Defs
public import Numeric.AnyArith.Impl
public import Numeric.AnyArith
public import Numeric.AnyReduce.Defs
public import Numeric.AnyReduce.Impl
public import Numeric.AnyReduce
public import Numeric.IO.Npy
public import Numeric.Format
public import Numeric.Notation
public import Numeric.Properties.AnyArith.Impl
public import Numeric.Properties.AnyArith
public import Numeric.Properties.AnyReduce.Impl
public import Numeric.Properties.AnyReduce
public import Numeric.Properties.Cast
public import Numeric.Properties.AnyCast.Impl
public import Numeric.Properties.AnyCast
public import Numeric.Properties.Complex
public import Numeric.Properties.DType
public import Numeric.Properties.FloatOrder
public import Numeric.Properties.NDArray.AdvancedIndex
public import Numeric.Properties.NDArray.MultiIndex
public import Numeric.Properties.NDArray.Split
public import Numeric.Properties.NDArray.Dims
public import Numeric.Properties.NDArray.Diagonal
public import Numeric.Properties.NDArray.Quantile
public import Numeric.Properties.NDArray.Pad
public import Numeric.Properties.NDArray.Compare
public import Numeric.Properties.NDArray.Edit
public import Numeric.Properties.NDArray.NanStats
public import Numeric.Properties.NDArray.Histogram
public import Numeric.Properties.NDArray.Products
public import Numeric.Properties.NDArray.Contraction
public import Numeric.Properties.NDArray.Rearrange
public import Numeric.Properties.NDArray.Assign
public import Numeric.Properties.NDArray.Affine
public import Numeric.Properties.NDArray.Basic
public import Numeric.Properties.NDArray.Broadcast.Impl
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.Properties.NDArray.Creation
public import Numeric.Properties.NDArray.Elementwise.Impl
public import Numeric.Properties.NDArray.Elementwise
public import Numeric.Properties.NDArray.Index
public import Numeric.Properties.NDArray.Join
public import Numeric.Properties.NDArray.Linalg
public import Numeric.Properties.NDArray.Manipulation
public import Numeric.Properties.Storage.Reduce
public import Numeric.Properties.NDArray.Fiber
public import Numeric.Properties.NDArray.Reduce
public import Numeric.Properties.Pairwise
public import Numeric.Properties.NDArray.Sum
public import Numeric.Properties.NDArray.Search
public import Numeric.Properties.NDArray.Set
public import Numeric.Properties.NDArray.Sort
public import Numeric.Properties.NDArray.Scan
public import Numeric.Properties.NDArray.Statistics
public import Numeric.Properties.NDArray.Utility.Impl
public import Numeric.Properties.NDArray.Utility
public import Numeric.Properties.Promotion
public import Numeric.Properties.Scalar.Ops
public import Numeric.Properties.Shape
public import Numeric.Properties.Storage
public import Numeric.Properties.Storage.Sort
public import Numeric.Properties.Storage.Unique
public import Numeric.Properties.Storage.Matmul

/-!
# Numeric

Numeric aims to be Lean's NumPy: n-dimensional arrays with the operations of the Python array API
standard, each with theorems that say what it computes. This library is Mathlib-free. Its
correspondence with Mathlib lives in NumericTheory.

See `PLAN.md` for the plan.
-/
