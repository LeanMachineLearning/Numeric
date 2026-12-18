import NumericCli.Common
import NumericCli.Quantile
import NumericCli.Statistics

/-!
# Application kernels: common definitions

Short names for the slices of NumPy's basic indexing, the parsing of the scalar arguments, and the
conversion of the inputs, for the kernels of `NumericBench.NPBench.*`.
-/

open Numeric NumericCli

namespace NumericBench.NPBench

/-- NumPy's slice `start:stop`. -/
def sl (start stop : Int) : IndexItem := .slice { start := some start, stop := some stop }

/-- NumPy's slice `start:`. -/
def sfrom (start : Int) : IndexItem := .slice { start := some start }

/-- NumPy's slice `:stop`. -/
def sto (stop : Int) : IndexItem := .slice { stop := some stop }

/-- NumPy's slice `:`. -/
def sall : IndexItem := .slice {}

/-- NumPy's slice `1:-1`: the interior along an axis. -/
def mid : IndexItem := sl 1 (-1)

/-- An integer index. -/
def ix (k : Int) : IndexItem := .int k

/-- A `float64` scalar as a 0-dimensional array, which broadcasts to any shape. -/
abbrev s (x : Float) : NDArray Float := .scalar x

/-- A natural number as a `float64` scalar array. -/
abbrev sn (k : Nat) : NDArray Float := .scalar k.toFloat

/-- Parses a float argument: a decimal number (`-1.5`) or `f:B`, the float with the bits `B`. -/
def parseF? (x : String) : Option Float :=
  if x.startsWith "f:" then Quantile.parseFloat x else Statistics.parseDecimal? x

/-- The inputs as `float64` arrays, or `none` if one of them has another data type. -/
def floats? (ins : List AnyNDArray) : Option (List (NDArray Float)) :=
  ins.mapM (HasDType.ofAny? (α := Float))

/-- Writes several results, the `k`-th to `out_k.npy`. -/
def writeParts {α : Type} [Storage α] [HasDType α] (out : Out) (xs : List (NDArray α)) :
    IO UInt32 := do
  for (x, k) in xs.zipIdx do
    (out.part k).save x
  return 0

/-- The entry of a 0-dimensional array (`0` for an array with no entry). -/
def item (a : NDArray Float) : Float := a.toArray[0]?.getD 0

end NumericBench.NPBench
