import NumericBench.NPBench.Common

/-!
# Application kernels: deep learning and others

The deep-learning kernels `softmax` and `mlp`, and the other kernels of NPBench that Numeric
expresses: `go_fast`, `arc_distance`, `compute`, `nbody`, `azimint_naive` and `mandelbrot1`. Each is
written as its NumPy version in `python/benchmarks/npbench.py` is. NPBench runs the deep-learning
kernels in `float32`; these run in `float64`.
-/

open Numeric NumericCli

namespace NumericBench.NPBench

/-- The softmax along the last axis, shifted by the maximum of each row. -/
def softmax (x : NDArray Float) : NDArray Float :=
  let e := (x - x.max (some [-1]) true).exp
  e / e.sum (some [-1]) true

/-- `relu`: the entrywise maximum with `0`. -/
def relu (x : NDArray Float) : NDArray Float := NDArray.maximum x (s 0)

/-- `mlp`: a perceptron with two hidden layers and a softmax output, on a batch `x`. -/
def mlp (x w1 b1 w2 b2 w3 b3 : NDArray Float) : NDArray Float :=
  let h := relu (x.matmul w1 + b1)
  let h := relu (h.matmul w2 + b2)
  softmax (h.matmul w3 + b3)

/-- `go_fast`: `a` plus the sum of the hyperbolic tangents of its diagonal. -/
def goFast (a : NDArray Float) : NDArray Float :=
  a + a.diagonal!.tanh.sum

/-- `arc_distance`: the great-circle distances between the points of colatitudes `θ₁`, `θ₂` and
longitudes `φ₁`, `φ₂` on the unit sphere (the haversine formula). -/
def arcDistance (t1 p1 t2 p2 : NDArray Float) : NDArray Float :=
  let temp := ((t2 - t1) / s 2).sin.square + t1.cos * t2.cos * ((p2 - p1) / s 2).sin.square
  s 2 * NDArray.atan2 temp.sqrt (s 1 - temp).sqrt

/-- `compute`: `clip(a1, 2, 10) * a + a2 * b + c`, on `int64` arrays. -/
def compute (a1 a2 : NDArray Int64) (a b c : Int64) : NDArray Int64 :=
  NDArray.clip a1 (.scalar 2) (.scalar 10) * .scalar a + a2 * .scalar b + .scalar c

/-- For each coordinate `x` of the positions (an `N × 3` array), the `N × N` array of the
differences `x[j] - x[i]` at `[i, j]`. -/
def separations (pos : NDArray Float) : List (NDArray Float) :=
  [sl 0 1, sl 1 2, sl 2 3].map fun c =>
    let x := pos.index! [sall, c]
    x.transpose - x

/-- The accelerations of the bodies in the gravitational field of the others, with a softening
length: `G * Σⱼ mⱼ (xⱼ - xᵢ) / |xⱼ - xᵢ|³` for each coordinate, a sum along the rows. -/
def nbodyAcc (mass pos : NDArray Float) (g softening : Float) : NDArray Float :=
  match separations pos with
  | [dx, dy, dz] =>
    let r2 := dx * dx + dy * dy + dz * dz + s (softening * softening)
    let invR3 := NDArray.where (r2.greater (s 0)) (r2.pow (s (-1.5))) r2
    NDArray.concat!
      ([dx, dy, dz].map fun d => (s g * (d * invR3) * mass.transpose).sum (some [1]) true) (some 1)
  | _ => pos -- unreachable: `separations` returns three arrays

/-- The kinetic and potential energies of the bodies. -/
def nbodyEnergy (mass pos vel : NDArray Float) (g : Float) : Float × Float :=
  let ke := s 0.5 * (mass * vel.square).sum
  match separations pos with
  | [dx, dy, dz] =>
    let r := (dx * dx + dy * dy + dz * dz).sqrt
    let invR := NDArray.where (r.greater (s 0)) (s 1 / r) r
    let pe := s g * ((-(mass * mass.transpose) * invR).triu! 1).sum
    (item ke, item pe)
  | _ => (item ke, 0) -- unreachable: `separations` returns three arrays

/-- `nbody`: `nt` leapfrog steps of the motion of bodies under gravity, from the masses (an `N × 1`
array), positions and velocities (`N × 3`), in the frame of the center of mass. Returns the kinetic
and potential energies after each step, starting from the initial ones. -/
def nbody (nt : Nat) (dt g softening : Float) (mass pos vel : NDArray Float) :
    List (NDArray Float) := Id.run do
  let mut pos := pos
  let mut vel := vel - (mass * vel).mean (some [0]) / mass.mean
  let mut acc := nbodyAcc mass pos g softening
  let (ke0, pe0) := nbodyEnergy mass pos vel g
  let mut ke := #[ke0]
  let mut pe := #[pe0]
  for _ in [0:nt] do
    vel := vel + acc * s dt / s 2
    pos := pos + vel * s dt
    acc := nbodyAcc mass pos g softening
    vel := vel + acc * s dt / s 2
    let (k, p) := nbodyEnergy mass pos vel g
    ke := ke.push k
    pe := pe.push p
  return [.ofArray1 ke, .ofArray1 pe]

/-- `azimint_naive`: the mean of `data` over each of `npt` rings of equal width of `radius`, up to
its maximum. -/
def azimintNaive (npt : Nat) (data radius : NDArray Float) : NDArray Float := Id.run do
  let rmax := item radius.max
  let mut res := Array.mkEmpty npt
  for i in [0:npt] do
    let r1 := rmax * i.toFloat / npt.toFloat
    let r2 := rmax * (i + 1).toFloat / npt.toFloat
    let ring := NDArray.logicalAnd ((s r1).lessEqual radius) (radius.less (s r2))
    res := res.push (item (data.maskIndex! ring).mean)
  return .ofArray1 res

/-- `mandelbrot1`: `maxiter` iterations of `z ↦ z² + c` on the grid of `xn × yn` points `c` of
`[xmin, xmax] × [ymin, ymax]`, written with the real and imaginary parts. A point stops moving once
`|z|` reaches `horizon`; its count is the last iteration at which it was below, or `0` if it never
left. Returns the real and imaginary parts of `z`, and the counts. -/
def mandelbrot (xmin xmax ymin ymax horizon : Float) (xn yn maxiter : Nat) :
    List AnyNDArray := Id.run do
  let cr := NDArray.linspace xmin xmax xn
  let ci := (NDArray.linspace ymin ymax yn).reshape? [-1, 1] |>.getD (.scalar 0)
  let h2 := s (horizon * horizon)
  let mut zr : NDArray Float := .zeros [yn, xn]
  let mut zi : NDArray Float := .zeros [yn, xn]
  let mut n : NDArray Int64 := .zeros [yn, xn]
  for it in [0:maxiter] do
    let inside := (zr * zr + zi * zi).less h2
    n := NDArray.where inside (.scalar it.toInt64) n
    let zr' := NDArray.where inside (zr * zr - zi * zi + cr) zr
    zi := NDArray.where inside (s 2 * zr * zi + ci) zi
    zr := zr'
  n := NDArray.where (n.equal (.scalar (maxiter - 1).toInt64)) (.scalar 0) n
  return [HasDType.toAny zr, HasDType.toAny zi, HasDType.toAny n]

/-- The operations of the deep-learning kernels and the others. -/
def miscOps : List Op := [
  ⟨"npbench.softmax", 1, fun out ins _ => match floats? ins with
    | some [x] => write out (softmax x)
    | _ => reject "softmax: array x"⟩,
  ⟨"npbench.mlp", 7, fun out ins _ => match floats? ins with
    | some [w2, x, w1, b1, b2, w3, b3] => write out (mlp x w1 b1 w2 b2 w3 b3)
    | _ => reject "mlp: arrays w2, input, w1, b1, b2, w3, b3"⟩,
  ⟨"npbench.go_fast", 1, fun out ins _ => match floats? ins with
    | some [a] => write out (goFast a)
    | _ => reject "go_fast: array a"⟩,
  ⟨"npbench.arc_distance", 4, fun out ins _ => match floats? ins with
    | some [t1, p1, t2, p2] => write out (arcDistance t1 p1 t2 p2)
    | _ => reject "arc_distance: arrays theta_1, phi_1, theta_2, phi_2"⟩,
  ⟨"npbench.compute", 2, fun out ins args =>
    match ins.mapM (HasDType.ofAny? (α := Int64)), args.mapM String.toInt? with
    | some [a1, a2], some [a, b, c] => write out (compute a1 a2 (.ofInt a) (.ofInt b) (.ofInt c))
    | _, _ => reject "compute: int64 arrays array_1, array_2, arguments a, b, c"⟩,
  ⟨"npbench.nbody", 3, fun out ins args => match floats? ins, args with
    | some [pos, vel, mass], [nt, dt, g, soft] =>
      match nt.toNat?, parseF? dt, parseF? g, parseF? soft with
      | some nt, some dt, some g, some soft => writeParts out (nbody nt dt g soft mass pos vel)
      | _, _, _, _ => reject "nbody: bad arguments"
    | _, _ => reject "nbody: arrays pos, vel, mass, arguments Nt, dt, G, softening"⟩,
  ⟨"npbench.azimint_naive", 2, fun out ins args => match floats? ins, args with
    | some [data, radius], [npt] => match npt.toNat? with
      | some npt => write out (azimintNaive npt data radius)
      | none => reject "azimint_naive: npt"
    | _, _ => reject "azimint_naive: arrays data, radius, argument npt"⟩,
  ⟨"npbench.mandelbrot1", 0, fun out _ args =>
    match args.mapM parseF?, args with
    | some [xmin, xmax, ymin, ymax, _, _, _, horizon], [_, _, _, _, xn, yn, maxiter, _] =>
      match xn.toNat?, yn.toNat?, maxiter.toNat? with
      | some xn, some yn, some maxiter => do
        for (r, k) in (mandelbrot xmin xmax ymin ymax horizon xn yn maxiter).zipIdx do
          (out.part k).saveAny r
        return 0
      | _, _, _ => reject "mandelbrot1: bad sizes"
    | _, _ => reject "mandelbrot1: arguments xmin, xmax, ymin, ymax, XN, YN, maxiter, horizon"⟩]

end NumericBench.NPBench
