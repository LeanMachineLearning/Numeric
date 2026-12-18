/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Linalg

/-!
# The code of the contractions along lists of axes

`tensordotAxesImpl?` and `vecdotCoreImpl?` compute `NDArray.tensordotAxes?` and
`NDArray.vecdotCore?` (`Numeric.NDArray.Contraction`, where the `@[csimp]` theorems
`tensordotAxes?_eq_tensordotAxesImpl?` and `vecdotCore?_eq_vecdotCoreImpl?` substitute them). They
move the contracted axes, as NumPy does, and run a matrix product: `tensordot?` and `matmulND?` of
`Numeric.NDArray.Linalg`, which run through the code of `matmulCore`.

The kernels `permuteDimsCopy?` and `moveaxisLast?` permute the axes without copying the array when
the axes are already in place. The theorems about this code are in
`Numeric.Properties.NDArray.Contraction.Impl`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- `a.permuteDims? p`, without copying `a` when `p` is the identity. -/
def permuteDimsCopy? (a : NDArray α) (p : List Nat) : Option (NDArray α) :=
  if p = List.range a.ndim then some a else a.permuteDims? p

/-- The code of `tensordotAxes?` (`Numeric.NDArray.Contraction`): as NumPy, it moves the
contracted axes of `a` to the end and those of `b` to the front (`permuteDims`, skipped when the axes
are already in place), then multiplies the matrices of the reshaped arrays (`tensordot?`,
`matmulCore`). Returns `none` if `axesA` and `axesB` have different lengths, if an axis is out of
range, if an axis appears twice in a list, or if the lengths of paired axes differ. -/
def tensordotAxesImpl? [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    Option (NDArray α) :=
  match tdAxes? a.ndim axesA, tdAxes? b.ndim axesB with
  | some ax, some bx =>
    if ax.length = bx.length then
      match a.permuteDimsCopy? (freeAxes a.ndim ax ++ ax),
        b.permuteDimsCopy? (bx ++ freeAxes b.ndim bx) with
      | some a', some b' => a'.tensordot? b' ax.length
      | _, _ => none
    else none
  | _, _ => none

/-- Moves the axis `k` of `a` to the end, as `moveaxis?`, without copying `a` when `k` is already
its last axis. -/
def moveaxisLast? (a : NDArray α) (k : Nat) : Option (NDArray α) :=
  if k + 1 = a.ndim then some a else a.moveaxis? k (a.ndim - 1)

/-- The code of `vecdotCore?` (`Numeric.NDArray.Contraction`): it moves the contracted axis to
the end, as a row of `a` and a column of `b`, and runs a batched matrix product of rows by columns
(`matmulND?`). -/
def vecdotCoreImpl? [Add α] [Mul α] [Zero α] (a b : NDArray α) (axis : Int := -1) :
    Option (NDArray α) :=
  match normalizeAxis a.ndim axis, normalizeAxis b.ndim axis with
  | some ka, some kb =>
    -- Move the contracted axis to the end, as a row of `a` and a column of `b`.
    match a.moveaxisLast? ka, b.moveaxisLast? kb with
    | some a', some b' =>
      if b'.ndim = 1 then
        -- A single vector `b`: the product of the matrix of the rows of `a` by the column `b`.
        let rows : Shape := a'.shape.dropLast
        match a'.reshape? [(rows.size : Int), (a'.shape.getLastD 0 : Int)],
          b'.reshape? [(b'.shape.getLastD 0 : Int), 1] with
        | some a'', some b'' =>
          match a''.matmulND? b'' with
          | some c => c.reshape? (rows.map Int.ofNat)
          | none => none
        | _, _ => none
      else
      -- Insert the axes of length one by reshaping, which does not copy the entries.
      match a'.reshape? ((a'.shape.insertIdx (a'.ndim - 1) 1).map Int.ofNat),
        b'.reshape? ((b'.shape ++ [1]).map Int.ofNat) with
      | some a'', some b'' =>
        match a''.matmulND? b'' with
        -- Remove the two axes of length one of the product.
        | some c => c.reshape? ((c.shape.take (c.ndim - 2)).map Int.ofNat)
        | none => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

end NDArray

end Numeric
