import NumericCli.Common

/-!
# Application kernels

Whole programs written with Numeric, after the kernels of NPBench
(<https://github.com/spcl/npbench>): each is an operation of `numeric-bench`, named
`npbench.<kernel>`, which `python/benchmarks/npbench.py` runs against its NumPy version.

`typed.add` adds two `float64` arrays with the types written out. Its benchmark, next to that of
`add`, shows what the data-type dispatch of `numeric-cli` costs.
-/

open Numeric NumericCli

namespace NumericBench.Apps

/-- `add` on `float64` arrays, without the data-type dispatch of `numeric-cli`. -/
def typedAdd : Op :=
  ⟨"typed.add", 2, fun out ins _ => match ins with
    | [a, b] => match HasDType.ofAny? (α := Float) a, HasDType.ofAny? (α := Float) b with
      | some x, some y => write out (x + y)
      | _, _ => reject "float64 only"
    | _ => reject "two inputs"⟩

/-- The application kernels. -/
def ops : List Op := [typedAdd]

end NumericBench.Apps
