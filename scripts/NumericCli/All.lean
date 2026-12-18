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
# All the operations of `numeric-cli`

`numeric-cli` runs one of them on `.npy` files, and `numeric-bench` times them.
-/

open Numeric

namespace NumericCli

/-- All the operations of `numeric-cli`. -/
def allOps : List Op :=
  Core.ops ++ DTypeOps.ops ++ Elementwise.ops ++ Statistics.ops ++ Join.ops ++ Sorting.ops ++
    Search.ops ++ SetOps.ops ++ AdvancedIndex.ops ++ Creation.ops ++ Keywords.ops ++
      SetIndex.ops ++ Split.ops ++ Diagonal.ops ++
        Quantile.ops ++ Pad.ops ++ Compare.ops ++ Edit.ops ++ NanStats.ops ++
        Histogram.ops ++ Products.ops ++ Rearrange.ops ++
        Assign.ops

end NumericCli
