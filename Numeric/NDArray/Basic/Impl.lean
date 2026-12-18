/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic.Defs

/-!
# The code of the arrays' constructors

The twins of the specifications of `Numeric.NDArray.Basic`, where the `@[csimp]` theorems substitute
them in compiled code: `ofFnImpl`, `ofArrayImpl`, `fullImpl` and `eyeImpl` write the buffer with the
loops of `Storage` (`Storage.ofFn`, `Storage.ofFn2`) and a machine-integer counter; `mapImpl`,
`mapSameImpl`, `zipWithSameShapeImpl` and `zipWithSameShapeSameImpl` read the buffers of their
arguments in order, and the `Same` versions write in place when the buffer is not shared.

Unlike the other `Impl` modules, this one is exposed, as `Numeric.NDArray.Basic` was: the statement
of `getElem_zipWithSameShapeImpl` reads the shape of `zipWithSameShapeImpl` by unfolding it.
-/

@[expose] public section

universe u v w

namespace Numeric

namespace NDArray

open Shape

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-- `ofFn`, computed by `Storage.ofFn`: a loop with a machine-integer counter. -/
@[inline] def ofFnImpl (s : Shape) (f : (i : List Nat) → InBounds i s → α) : NDArray α where
  shape := s
  buf := Storage.ofFn s.size fun k => f (unflattenIndex s k) (inBounds_unflattenIndex k.2)
  size_buf := by simp

/-- `ofArray`, copying the entries of `xs` in order. -/
def ofArrayImpl (s : Shape) (xs : Array α) (h : xs.size = s.size) : NDArray α where
  shape := s
  buf := Storage.ofFn xs.size fun k => xs[k]
  size_buf := by simp [h]

/-- `full`, writing `x` at each position. -/
def fullImpl (s : Shape) (x : α) : NDArray α where
  shape := s
  buf := Storage.ofFn s.size fun _ => x
  size_buf := by simp

/-- `eye`, row by row: the entry `l` of row `q` is `1` when `l = q + k`, without a multi-index per
entry. -/
@[specialize] def eyeImpl [Zero α] [One α] (n : Nat) (m : Nat := n) (k : Int := 0) : NDArray α where
  shape := [n, m]
  buf := Storage.ofFn2 n m (fun q _ => (q : Int) + k) fun d l _ => if (l : Int) = d then 1 else 0
  size_buf := by simp [Storage.size_eq]

/-- `map`, reading the buffer of `a` in order. -/
@[inline] def mapImpl (f : α → β) (a : NDArray α) : NDArray β where
  shape := a.shape
  buf := Storage.map f a.buf
  size_buf := by simp [a.size_buf]

/-- `mapSame`, in place when the buffer of `a` is not shared. -/
@[inline] def mapSameImpl (f : α → α) (a : NDArray α) : NDArray α where
  shape := a.shape
  buf := Storage.mapSame f a.buf
  size_buf := by simp [a.size_buf]

/-- `zipWithSameShape`, reading the buffers of `a` and `b` in order. -/
@[inline] def zipWithSameShapeImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) : NDArray γ where
  shape := a.shape
  buf := Storage.zipWith f a.buf b.buf (by rw [a.size_buf, b.size_buf, h])
  size_buf := by simp [a.size_buf]

/-- `zipWithSameShapeSame`, in place in the buffer of `a` when it is not shared. -/
@[inline] def zipWithSameShapeSameImpl (f : α → β → α) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) : NDArray α where
  shape := a.shape
  buf := Storage.zipWithSame f a.buf b.buf (by rw [a.size_buf, b.size_buf, h])
  size_buf := by simp [a.size_buf]

end NDArray

end Numeric
