import NumericCli.Common
import NumericCli.Core
import NumericCli.DType
import NumericCli.Elementwise
import NumericCli.Statistics
import NumericCli.Join
import NumericCli.Sort
import NumericCli.Search
import NumericCli.Set
import NumericCli.AdvancedIndex
import NumericCli.Creation
import NumericCli.Keywords
import NumericCli.SetIndex
import NumericCli.Split
import NumericCli.Diagonal
import NumericCli.Quantile
import NumericCli.Pad
import NumericCli.Compare
import NumericCli.Edit
import NumericCli.NanStats
import NumericCli.Histogram
import NumericCli.Products
import NumericCli.Rearrange
import NumericCli.Assign

/-!
# `numeric-cli`

Runs one Numeric operation on arrays read from `.npy` files and writes the result to a `.npy` file.
The differential tests in `python/` run the same operation in NumPy and compare.

```
numeric-cli OP OUT IN... ARG...
```

An operation that NumPy would reject (incompatible shapes, out-of-range index, …) prints
`error: …` on the standard error and exits with code 2.

Each area of the library registers its operations in a list in `scripts/NumericCli/`; add new lists
to `allOps`.
-/

open Numeric NumericCli

/-- All the operations of `numeric-cli`. -/
def allOps : List Op :=
  Core.ops ++ DTypeOps.ops ++ Elementwise.ops ++ Statistics.ops ++ Join.ops ++ Sorting.ops ++
    Search.ops ++ SetOps.ops ++ AdvancedIndex.ops ++ Creation.ops ++ Keywords.ops ++
      SetIndex.ops ++ Split.ops ++ Diagonal.ops ++
        Quantile.ops ++ Pad.ops ++ Compare.ops ++ Edit.ops ++ NanStats.ops ++
        Histogram.ops ++ Products.ops ++ Rearrange.ops ++
        Assign.ops

def main (args : List String) : IO UInt32 := do
  match args with
  | op :: out :: rest =>
    match allOps.find? (·.name == op) with
    | none => reject s!"unknown operation {op}"
    | some o =>
      let inputs ← (rest.take o.arity).mapM fun (p : String) => AnyNDArray.load p
      o.run out inputs (rest.drop o.arity)
  | _ =>
    IO.eprintln "usage: numeric-cli OP OUT IN... ARG..."
    return 1
