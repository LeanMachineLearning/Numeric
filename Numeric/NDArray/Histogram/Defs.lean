/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Creation
public import Numeric.NDArray.Statistics

/-!
# The bins of `histogram`

The definitions that the specifications of `histogram` (`Numeric.NDArray.Histogram`) share with
their code (`Numeric.NDArray.Histogram.Impl`): the first and last edges and the width of the range
(`histOuterFloat`, `histOuterInt`), the edges (`histEdges`) and the bin of an entry (`histBin`), as
NumPy computes them.
-/

@[expose] public section

namespace Numeric

namespace NDArray

/-- The bin of the entry `x` (in the range) among `n` bins of edges `edges`, as NumPy's
`histogram` computes it. -/
def histBin (edges : Array Float) (first denom : Float) (n : Nat) (x : Float) : Nat :=
  let i := (((x - first) / denom) * Float.ofNat n).toUInt64.toNat
  let i := if i = n then n - 1 else i
  let i := if x < edges.getD i 0 then i - 1 else i
  if x ≥ edges.getD (i + 1) 0 && i ≠ n - 1 then i + 1 else i

/-- The `n + 1` edges of `histogram` from the first and last edges (as NumPy's `_get_outer_edges`
computes them). `none` where NumPy raises: too many bins for the range. -/
def histEdges (first last : Float) (n : Nat) : Option (Array Float) :=
  let edges := (linspace first last (n + 1)).toArray
  if (List.range n).any fun i => edges.getD i 0 ≥ edges.getD (i + 1) 0 then none else some edges

/-- The first and last edges, and the width, of `histogram` on integer entries: the range if given,
otherwise the smallest and largest entries; equal edges are widened by `0.5`. The width of a range
of integers is their difference, converted to `float64`. -/
def histOuterInt (vs : List Int) (range : Option (Float × Float)) :
    Option (Float × Float × Float) :=
  match range with
  | some (f, l) =>
    if f > l || !(f.isFinite && l.isFinite) then none
    else if f == l then some (f - 0.5, l + 0.5, (l + 0.5) - (f - 0.5)) else some (f, l, l - f)
  | none =>
    match vs with
    | [] => some (0, 1, 1)
    | v :: rest =>
      let mn := rest.foldl (fun a b => if b < a then b else a) v
      let mx := rest.foldl (fun a b => if a < b then b else a) v
      if mn = mx then some (Float.ofInt mn - 0.5, Float.ofInt mx + 0.5,
        (Float.ofInt mx + 0.5) - (Float.ofInt mn - 0.5))
      else some (Float.ofInt mn, Float.ofInt mx, Float.ofNat (mx - mn).toNat)

/-- The first and last edges, and the width, of `histogram` on `float64` entries. -/
def histOuterFloat (a : NDArray Float) (range : Option (Float × Float)) :
    Option (Float × Float × Float) :=
  let fin (f l : Float) : Option (Float × Float × Float) :=
    if !(f.isFinite && l.isFinite) then none
    else if f == l then some (f - 0.5, l + 0.5, (l + 0.5) - (f - 0.5)) else some (f, l, l - f)
  match range with
  | some (f, l) => if f > l then none else fin f l
  | none =>
    if a.toArray.size = 0 then some (0, 1, 1)
    else do
      let mn ← a.min? none
      let mx ← a.max? none
      fin (mn.toArray.getD 0 0) (mx.toArray.getD 0 0)

end NDArray

end Numeric
