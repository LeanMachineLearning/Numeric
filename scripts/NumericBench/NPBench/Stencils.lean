import NumericBench.NPBench.Common

/-!
# Application kernels: stencils and iterations

The iterated kernels of NPBench: the PolyBench stencils `jacobi_1d`, `jacobi_2d`, `heat_3d` and
`fdtd_2d`, the shortest paths of `floyd_warshall`, and the lid-driven cavity flow `cavity_flow` (the
Navier–Stokes equations on a grid). Each time step reads slices of the arrays (copies, in Numeric)
and writes the updated region in place with `setIndex!`, as the NumPy versions in
`python/benchmarks/npbench.py` assign to slices.
-/

open Numeric NumericCli

namespace NumericBench.NPBench

/-- A step of `jacobi_1d`: `b[1:-1] = 0.33333 * (a[:-2] + a[1:-1] + a[2:])`. -/
def jacobi1dStep (a b : NDArray Float) : NDArray Float :=
  b.setIndex! [mid] (s 0.33333 * (a.index! [sto (-2)] + a.index! [mid] + a.index! [sfrom 2]))

/-- `jacobi_1d`: `tsteps - 1` rounds of a step from `A` to `B` and a step from `B` to `A`. Returns
`A` and `B`. -/
def jacobi1d (tsteps : Nat) (a b : NDArray Float) : List (NDArray Float) := Id.run do
  let mut a := a
  let mut b := b
  for _ in [1:tsteps] do
    b := jacobi1dStep a b
    a := jacobi1dStep b a
  return [a, b]

/-- A step of `jacobi_2d`: the interior of `b` becomes `0.2` times the sum of the five-point
neighborhood in `a`. -/
def jacobi2dStep (a b : NDArray Float) : NDArray Float :=
  b.setIndex! [mid, mid] (s 0.2 * (a.index! [mid, mid] + a.index! [mid, sto (-2)]
    + a.index! [mid, sfrom 2] + a.index! [sfrom 2, mid] + a.index! [sto (-2), mid]))

/-- `jacobi_2d`: `tsteps - 1` rounds of a step from `A` to `B` and a step from `B` to `A`. Returns
`A` and `B`. -/
def jacobi2d (tsteps : Nat) (a b : NDArray Float) : List (NDArray Float) := Id.run do
  let mut a := a
  let mut b := b
  for _ in [1:tsteps] do
    b := jacobi2dStep a b
    a := jacobi2dStep b a
  return [a, b]

/-- A step of `heat_3d`: the interior of `b` becomes the interior of `a` plus `0.125` times its
second differences along the three axes. -/
def heat3dStep (a b : NDArray Float) : NDArray Float :=
  let c := a.index! [mid, mid, mid]
  b.setIndex! [mid, mid, mid]
    (s 0.125 * (a.index! [sfrom 2, mid, mid] - s 2 * c + a.index! [sto (-2), mid, mid])
      + s 0.125 * (a.index! [mid, sfrom 2, mid] - s 2 * c + a.index! [mid, sto (-2), mid])
      + s 0.125 * (a.index! [mid, mid, sfrom 2] - s 2 * c + a.index! [mid, mid, sto (-2)]) + c)

/-- `heat_3d`: `tsteps - 1` rounds of a step from `A` to `B` and a step from `B` to `A`. Returns `A`
and `B`. -/
def heat3d (tsteps : Nat) (a b : NDArray Float) : List (NDArray Float) := Id.run do
  let mut a := a
  let mut b := b
  for _ in [1:tsteps] do
    b := heat3dStep a b
    a := heat3dStep b a
  return [a, b]

/-- `fdtd_2d`: the finite-difference time-domain method for Maxwell's equations in two dimensions,
one time step per entry of `fict` (the value of `ey` on its first row at that step). Returns `ex`,
`ey` and `hz`. -/
def fdtd2d (ex ey hz fict : NDArray Float) : List (NDArray Float) := Id.run do
  let mut ex := ex
  let mut ey := ey
  let mut hz := hz
  for t in [0:fict.shape.headD 0] do
    ey := ey.setIndex! [ix 0] (fict.index! [ix t])
    ey := ey.setIndex! [sfrom 1]
      (ey.index! [sfrom 1] - s 0.5 * (hz.index! [sfrom 1] - hz.index! [sto (-1)]))
    ex := ex.setIndex! [sall, sfrom 1]
      (ex.index! [sall, sfrom 1] - s 0.5 * (hz.index! [sall, sfrom 1] - hz.index! [sall, sto (-1)]))
    hz := hz.setIndex! [sto (-1), sto (-1)]
      (hz.index! [sto (-1), sto (-1)] - s 0.7 * (ex.index! [sto (-1), sfrom 1]
        - ex.index! [sto (-1), sto (-1)] + ey.index! [sfrom 1, sto (-1)]
        - ey.index! [sto (-1), sto (-1)]))
  return [ex, ey, hz]

/-- `floyd_warshall`: the lengths of the shortest paths, from the lengths of the edges, by allowing
the vertices `0`, `1`, … in turn as intermediate vertices:
`path = minimum(path, add.outer(path[:, k], path[k, :]))`. -/
def floydWarshall (path : NDArray Int32) : NDArray Int32 := Id.run do
  let mut path := path
  for k in [0:path.shape.headD 0] do
    path := NDArray.minimum path
      (NDArray.outerWith (· + ·) (path.index! [sall, ix k]) (path.index! [ix k]))
  return path

/-- The source term of the pressure equation of `cavity_flow`, at the interior points. -/
def cavitySource (rho dt dx dy : Float) (u v : NDArray Float) : NDArray Float :=
  let dudx := (u.index! [mid, sfrom 2] - u.index! [mid, sto (-2)]) / s (2 * dx)
  let dudy := (u.index! [sfrom 2, mid] - u.index! [sto (-2), mid]) / s (2 * dy)
  let dvdx := (v.index! [mid, sfrom 2] - v.index! [mid, sto (-2)]) / s (2 * dx)
  let dvdy := (v.index! [sfrom 2, mid] - v.index! [sto (-2), mid]) / s (2 * dy)
  s rho * (s (1 / dt) * (dudx + dvdy) - dudx * dudx - s 2 * dudy * dvdx - dvdy * dvdy)

/-- `nit` Jacobi steps of the pressure equation of `cavity_flow` with the source `b` (at the
interior points), each followed by the boundary conditions. -/
def cavityPressure (nit : Nat) (dx dy : Float) (b p : NDArray Float) : NDArray Float := Id.run do
  let dx2 := dx * dx
  let dy2 := dy * dy
  let den := 2 * (dx2 + dy2)
  let mut p := p
  for _ in [0:nit] do
    let inner := ((p.index! [mid, sfrom 2] + p.index! [mid, sto (-2)]) * s dy2
      + (p.index! [sfrom 2, mid] + p.index! [sto (-2), mid]) * s dx2) / s den
      - s (dx2 * dy2 / den) * b
    p := p.setIndex! [mid, mid] inner
    p := p.setIndex! [sall, ix (-1)] (p.index! [sall, ix (-2)])
    p := p.setIndex! [ix 0] (p.index! [ix 1])
    p := p.setIndex! [sall, ix 0] (p.index! [sall, ix 1])
    p := p.fillIndex! [ix (-1)] 0
  return p

/-- `cavity_flow`: `nt` time steps of the lid-driven cavity flow on the square `[0, 2]²`, from the
velocities `u`, `v` and the pressure `p`, with `nit` pressure iterations per step. Returns `u`, `v`
and `p`. -/
def cavityFlow (nt nit : Nat) (rho nu : Float) (u v p : NDArray Float) : List (NDArray Float) :=
  Id.run do
  let ny := u.shape.headD 0
  let nx := u.shape.getD 1 0
  let dx := 2 / (nx - 1).toFloat
  let dy := 2 / (ny - 1).toFloat
  let dt := 0.1 / ((nx - 1) * (ny - 1)).toFloat
  let mut u := u
  let mut v := v
  let mut p := p
  for _ in [0:nt] do
    p := cavityPressure nit dx dy (cavitySource rho dt dx dy u v) p
    let uc := u.index! [mid, mid]
    let ue := u.index! [mid, sfrom 2]
    let uw := u.index! [mid, sto (-2)]
    let un := u.index! [sfrom 2, mid]
    let us := u.index! [sto (-2), mid]
    let vc := v.index! [mid, mid]
    let ve := v.index! [mid, sfrom 2]
    let vw := v.index! [mid, sto (-2)]
    let vn := v.index! [sfrom 2, mid]
    let vs := v.index! [sto (-2), mid]
    let u' := uc - uc * s (dt / dx) * (uc - uw) - vc * s (dt / dy) * (uc - us)
      - s (dt / (2 * rho * dx)) * (p.index! [mid, sfrom 2] - p.index! [mid, sto (-2)])
      + s nu * (s (dt / (dx * dx)) * (ue - s 2 * uc + uw)
        + s (dt / (dy * dy)) * (un - s 2 * uc + us))
    let v' := vc - uc * s (dt / dx) * (vc - vw) - vc * s (dt / dy) * (vc - vs)
      - s (dt / (2 * rho * dy)) * (p.index! [sfrom 2, mid] - p.index! [sto (-2), mid])
      + s nu * (s (dt / (dx * dx)) * (ve - s 2 * vc + vw)
        + s (dt / (dy * dy)) * (vn - s 2 * vc + vs))
    u := u.setIndex! [mid, mid] u'
    v := v.setIndex! [mid, mid] v'
    u := ((u.fillIndex! [ix 0] 0).fillIndex! [sall, ix 0] 0).fillIndex! [sall, ix (-1)] 0
    u := u.fillIndex! [ix (-1)] 1
    v := (((v.fillIndex! [ix 0] 0).fillIndex! [ix (-1)] 0).fillIndex! [sall, ix 0] 0).fillIndex!
      [sall, ix (-1)] 0
  return [u, v, p]

/-- The operations of the stencil kernels. -/
def stencilOps : List Op := [
  ⟨"npbench.jacobi_1d", 2, fun out ins args => match floats? ins, args with
    | some [a, b], [t] => match t.toNat? with
      | some t => writeParts out (jacobi1d t a b)
      | none => reject "jacobi_1d: TSTEPS"
    | _, _ => reject "jacobi_1d: arrays A, B, argument TSTEPS"⟩,
  ⟨"npbench.jacobi_2d", 2, fun out ins args => match floats? ins, args with
    | some [a, b], [t] => match t.toNat? with
      | some t => writeParts out (jacobi2d t a b)
      | none => reject "jacobi_2d: TSTEPS"
    | _, _ => reject "jacobi_2d: arrays A, B, argument TSTEPS"⟩,
  ⟨"npbench.heat_3d", 2, fun out ins args => match floats? ins, args with
    | some [a, b], [t] => match t.toNat? with
      | some t => writeParts out (heat3d t a b)
      | none => reject "heat_3d: TSTEPS"
    | _, _ => reject "heat_3d: arrays A, B, argument TSTEPS"⟩,
  ⟨"npbench.fdtd_2d", 4, fun out ins _ => match floats? ins with
    | some [ex, ey, hz, fict] => writeParts out (fdtd2d ex ey hz fict)
    | _ => reject "fdtd_2d: arrays ex, ey, hz, fict"⟩,
  ⟨"npbench.floyd_warshall", 1, fun out ins _ => match ins with
    | [path] => match HasDType.ofAny? (α := Int32) path with
      | some path => write out (floydWarshall path)
      | none => reject "floyd_warshall: an int32 array"
    | _ => reject "floyd_warshall: array path"⟩,
  ⟨"npbench.cavity_flow", 3, fun out ins args => match floats? ins, args with
    | some [u, v, p], [nt, nit, rho, nu] =>
      match nt.toNat?, nit.toNat?, parseF? rho, parseF? nu with
      | some nt, some nit, some rho, some nu => writeParts out (cavityFlow nt nit rho nu u v p)
      | _, _, _, _ => reject "cavity_flow: bad arguments"
    | _, _ => reject "cavity_flow: arrays u, v, p, arguments nt, nit, rho, nu"⟩]

end NumericBench.NPBench
