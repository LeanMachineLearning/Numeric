/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
public import Numeric.Properties.NDArray.Join

/-!
# The arrays that `diff` concatenates

`diffParts` lists `prepend`, `a` and `append`, the arrays that NumPy's `diff` concatenates along its
axis before taking differences (`diffEdge` broadcasts a 0-dimensional `prepend` or `append`). They
are compositions of specifications, below both `NDArray.diffWith?` (`Numeric.NDArray.Utility`) and
its code `diffWithImpl?` (`Numeric.NDArray.Utility.Impl`), which both use them.
-/

@[expose] public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem broadcastsTo_nil (r : Shape) : BroadcastsTo [] r :=
  ⟨Nat.zero_le _, by simp⟩

/-- An array `prepend` or `append` of `diff` along the axis `ax` of `a`: a 0-dimensional array is
broadcast to the shape of `a` with one entry along `ax`, as NumPy does. -/
def diffEdge (a : NDArray α) (ax : Nat) (b : NDArray α) : NDArray α :=
  if h : b.ndim = 0 then
    b.broadcastTo (a.shape.set ax 1) (by
      rw [List.length_eq_zero_iff.1 h]; exact broadcastsTo_nil _)
  else b

/-- The arrays that `diff` concatenates along its axis: `prepend`, `a`, `append`. -/
def diffParts (a : NDArray α) (ax : Nat) (prepend append : Option (NDArray α)) : List (NDArray α) :=
  (prepend.map (diffEdge a ax)).toList ++ a :: (append.map (diffEdge a ax)).toList

theorem lt_ndim_concat {as : List (NDArray α)} {ax : Nat} (h : ConcatCompat (shapes as) ax) :
    ax < (concat as ax h).shape.length := by
  rw [shape_concat, concatShape, List.length_set]
  exact h.axis_lt

end NDArray

end Numeric
