import NumericBench.NPBench.Common

/-!
# Application kernels: linear algebra

The kernels of PolyBench built on matrix products, as NPBench runs them: `gemm`, `k2mm`, `k3mm`,
`atax`, `bicg`, `mvt`, `gesummv`, `gemver`, `doitgen`, `syrk`, `syr2k`, `covariance` and
`correlation`. Each is a function on `float64` arrays, written as its NumPy version in
`python/benchmarks/npbench.py` is, and an operation `npbench.<kernel>` of `numeric-bench`.
-/

open Numeric NumericCli

namespace NumericBench.NPBench

/-- `gemm`: `alpha * A @ B + beta * C`. -/
def gemm (alpha beta : Float) (a b c : NDArray Float) : NDArray Float :=
  (s alpha * a).matmul b + s beta * c

/-- `k2mm`: `alpha * A @ B @ C + beta * D`. -/
def k2mm (alpha beta : Float) (a b c d : NDArray Float) : NDArray Float :=
  ((s alpha * a).matmul b).matmul c + s beta * d

/-- `k3mm`: `A @ B @ C @ D`. -/
def k3mm (a b c d : NDArray Float) : NDArray Float :=
  ((a.matmul b).matmul c).matmul d

/-- `atax`: `(A @ x) @ A`, that is `Aᵀ (A x)`. -/
def atax (a x : NDArray Float) : NDArray Float :=
  (a.matmul x).matmul a

/-- `bicg`: `r @ A` and `A @ p`. -/
def bicg (a p r : NDArray Float) : List (NDArray Float) :=
  [r.matmul a, a.matmul p]

/-- `mvt`: `x1 + A @ y1` and `x2 + y2 @ A`. -/
def mvt (a x1 x2 y1 y2 : NDArray Float) : List (NDArray Float) :=
  [x1 + a.matmul y1, x2 + y2.matmul a]

/-- `gesummv`: `alpha * (A @ x) + beta * (B @ x)`. -/
def gesummv (alpha beta : Float) (a b x : NDArray Float) : NDArray Float :=
  s alpha * a.matmul x + s beta * b.matmul x

/-- `gemver`: a rank-2 update of `A`, then two matrix-vector products with it. Returns the updated
`A`, `x` and `w`. -/
def gemver (alpha beta : Float) (a u1 v1 u2 v2 w x y z : NDArray Float) : List (NDArray Float) :=
  let a := a + u1.outer v1 + u2.outer v2
  let x := x + s beta * y.matmul a + z
  let w := w + s alpha * a.matmul x
  [a, x, w]

/-- `doitgen`: `A @ C4`, the product of each row `A[r, q, :]` with `C4`. -/
def doitgen (a c4 : NDArray Float) : NDArray Float :=
  a.matmul c4

/-- `syrk`: the lower triangle of `beta * C + alpha * A @ Aᵀ`, above it `C`. -/
def syrk (alpha beta : Float) (a c : NDArray Float) : NDArray Float :=
  (s beta * c + s alpha * a.matmul a.transpose).tril! + c.triu! 1

/-- `syr2k`: the lower triangle of `beta * C + alpha * (A @ Bᵀ + B @ Aᵀ)`, above it `C`. -/
def syr2k (alpha beta : Float) (a b c : NDArray Float) : NDArray Float :=
  (s beta * c + s alpha * (a.matmul b.transpose + b.matmul a.transpose)).tril! + c.triu! 1

/-- `covariance`: the covariance matrix of the columns of `data` (one observation per row). -/
def covariance (data : NDArray Float) : NDArray Float :=
  let n := data.shape.headD 0
  let d := data - data.mean (some [0])
  d.transpose.matmul d / sn (n - 1)

/-- `correlation`: the correlation matrix of the columns of `data`, where a standard deviation of at
most `0.1` counts as `1`, with ones on the diagonal. -/
def correlation (data : NDArray Float) : NDArray Float :=
  let n := data.shape.headD 0
  let m := data.shape.getD 1 0
  let std := data.std (some [0])
  let std := NDArray.where (std.lessEqual (s 0.1)) (s 1) std
  let d := (data - data.mean (some [0])) / (s n.toFloat.sqrt * std)
  let corr := d.transpose.matmul d
  NDArray.where ((NDArray.eye m : NDArray Float).equal (s 1)) (s 1) corr

/-- The operations of the linear-algebra kernels. -/
def linearAlgebraOps : List Op := [
  ⟨"npbench.gemm", 3, fun out ins args => match floats? ins, args.mapM parseF? with
    | some [a, b, c], some [alpha, beta] => write out (gemm alpha beta a b c)
    | _, _ => reject "gemm: arrays A, B, C, arguments alpha, beta"⟩,
  ⟨"npbench.k2mm", 4, fun out ins args => match floats? ins, args.mapM parseF? with
    | some [a, b, c, d], some [alpha, beta] => write out (k2mm alpha beta a b c d)
    | _, _ => reject "k2mm: arrays A, B, C, D, arguments alpha, beta"⟩,
  ⟨"npbench.k3mm", 4, fun out ins _ => match floats? ins with
    | some [a, b, c, d] => write out (k3mm a b c d)
    | _ => reject "k3mm: arrays A, B, C, D"⟩,
  ⟨"npbench.atax", 2, fun out ins _ => match floats? ins with
    | some [a, x] => write out (atax a x)
    | _ => reject "atax: arrays A, x"⟩,
  ⟨"npbench.bicg", 3, fun out ins _ => match floats? ins with
    | some [a, p, r] => writeParts out (bicg a p r)
    | _ => reject "bicg: arrays A, p, r"⟩,
  ⟨"npbench.mvt", 5, fun out ins _ => match floats? ins with
    | some [a, x1, x2, y1, y2] => writeParts out (mvt a x1 x2 y1 y2)
    | _ => reject "mvt: arrays A, x1, x2, y1, y2"⟩,
  ⟨"npbench.gesummv", 3, fun out ins args => match floats? ins, args.mapM parseF? with
    | some [a, b, x], some [alpha, beta] => write out (gesummv alpha beta a b x)
    | _, _ => reject "gesummv: arrays A, B, x, arguments alpha, beta"⟩,
  ⟨"npbench.gemver", 9, fun out ins args => match floats? ins, args.mapM parseF? with
    | some [a, u1, v1, u2, v2, w, x, y, z], some [alpha, beta] =>
      writeParts out (gemver alpha beta a u1 v1 u2 v2 w x y z)
    | _, _ => reject "gemver: arrays A, u1, v1, u2, v2, w, x, y, z, arguments alpha, beta"⟩,
  ⟨"npbench.doitgen", 2, fun out ins _ => match floats? ins with
    | some [a, c4] => write out (doitgen a c4)
    | _ => reject "doitgen: arrays A, C4"⟩,
  ⟨"npbench.syrk", 2, fun out ins args => match floats? ins, args.mapM parseF? with
    | some [a, c], some [alpha, beta] => write out (syrk alpha beta a c)
    | _, _ => reject "syrk: arrays A, C, arguments alpha, beta"⟩,
  ⟨"npbench.syr2k", 3, fun out ins args => match floats? ins, args.mapM parseF? with
    | some [a, b, c], some [alpha, beta] => write out (syr2k alpha beta a b c)
    | _, _ => reject "syr2k: arrays A, B, C, arguments alpha, beta"⟩,
  ⟨"npbench.covariance", 1, fun out ins _ => match floats? ins with
    | some [data] => write out (covariance data)
    | _ => reject "covariance: array data"⟩,
  ⟨"npbench.correlation", 1, fun out ins _ => match floats? ins with
    | some [data] => write out (correlation data)
    | _ => reject "correlation: array data"⟩]

end NumericBench.NPBench
