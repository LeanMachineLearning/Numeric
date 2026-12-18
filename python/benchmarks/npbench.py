"""Application kernels after NPBench (<https://github.com/spcl/npbench>, Ziogas et al., ICS 2021),
written from their mathematical definitions: each runs as the operation `npbench.<kernel>` of
`numeric-bench` (`scripts/NumericBench/NPBench/*.lean`) and as NumPy code here.

Each kernel is measured at NPBench's presets `S` and `M` (`bench_info/<kernel>.json` there, sized so
that NumPy takes about 10 and 100 ms on a multicore machine), with `n` the number of entries of its
main input, which comes first. Another `n` scales the lengths of the `S` preset to it (and the
number of steps, for the stencils). The declared complexity is the one closest to the growth of the
work from `S` to `M`: the presets also change the number of steps, so it is not always the
asymptotic one.

The inputs are random (`data.random`), except where the kernel needs data of a given kind. NPBench
runs the deep-learning kernels in `float32`; these run in `float64`.

Kernels not ported, and why: `UNPORTED`.
"""

import math
import struct

import numpy as np

from . import data
from .core import Case, benchmark

UNPORTED = {
    "adi, cholesky, cholesky2, durbin, gramschmidt, lu, ludcmp, trisolv, symm, trmm, deriche,"
    " seidel_2d, nussinov, vadv":
        "triangular solves, factorizations or recurrences: loops over scalars or rows with a"
        " dependency from one iteration to the next, not array programs",
    "contour_integral": "needs a linear solver (`numpy.linalg.solve`)",
    "stockham_fft": "an FFT",
    "spmv": "a sparse matrix (CSR)",
    "crc16": "a scalar loop over bytes",
    "mandelbrot2": "compresses the arrays with `nonzero` at each iteration; `mandelbrot1` is ported",
    "conv2d_bias, lenet, resnet": "convolutions; expressible with slices and sums, not ported yet",
    "azimint_hist, channel_flow, covariance2, hdiff, scattering_self_energies":
        "expressible, not ported yet (variants of ported kernels, histograms, complex contractions)",
}


def farg(x):
    """A float argument of `numeric-bench`: `f:` and its bits, which Numeric reads exactly."""
    return f"f:{struct.unpack('<Q', struct.pack('<d', float(x)))[0]}"


def kernel(name, presets, main, complexity, lengths=(), dims=2):
    """Registers the builder `f(**params)` as the benchmark of `npbench.<name>`, at the sizes of the
    presets (`main(**params)`, the entries of the main input). For another `n`, the parameters
    `lengths` of the first preset are scaled so that the main input, which has `dims` dimensions,
    has about `n` entries."""
    sizes = tuple(main(**p) for p in presets.values())
    first, n0 = next(iter(presets.values())), sizes[0]

    def params(n):
        for p, m in zip(presets.values(), sizes):
            if m == n:
                return p
        f = (n / n0) ** (1 / dims)
        return {k: max(3, round(v * f)) if k in lengths else v for k, v in first.items()}

    def wrap(build):
        def builder(n):
            return build(**params(n))
        benchmark(f"npbench.{name}", complexity=complexity, sizes=sizes, name=f"npbench.{name}")(builder)
        return build

    return wrap


def rand(shape, seed, low=-1.0, high=1.0):
    return data.random(shape, "float64", seed, low, high)


# --- linear algebra (PolyBench) -------------------------------------------------------------------

@kernel("gemm", {"S": dict(NI=1000, NJ=1100, NK=1200), "M": dict(NI=2500, NJ=2750, NK=3000)},
        lambda NI, NJ, NK: NI * NK, "n^1.5", ("NI", "NJ", "NK"))
def gemm(NI, NJ, NK):
    A, B, C = rand((NI, NK), 0), rand((NK, NJ), 1), rand((NI, NJ), 2)
    alpha, beta = 1.5, 1.2
    return Case([A, B, C], [farg(alpha), farg(beta)], lambda: alpha * A @ B + beta * C,
                flops=2.0 * NI * NJ * NK, signed_zeros=False)


@kernel("k2mm", {"S": dict(NI=800, NJ=850, NK=900, NL=950), "M": dict(NI=2000, NJ=2250, NK=2500, NL=2750)},
        lambda NI, NJ, NK, NL: NI * NK, "n^1.5", ("NI", "NJ", "NK", "NL"))
def k2mm(NI, NJ, NK, NL):
    A, B, C, D = rand((NI, NK), 0), rand((NK, NJ), 1), rand((NJ, NL), 2), rand((NI, NL), 3)
    alpha, beta = 1.5, 1.2
    return Case([A, B, C, D], [farg(alpha), farg(beta)], lambda: alpha * A @ B @ C + beta * D,
                flops=2.0 * NI * NJ * (NK + NL), signed_zeros=False)


@kernel("k3mm", {"S": dict(NI=800, NJ=850, NK=900, NL=950, NM=1000),
                 "M": dict(NI=2000, NJ=2200, NK=2400, NL=2600, NM=2800)},
        lambda NI, NJ, NK, NL, NM: NI * NK, "n^1.5", ("NI", "NJ", "NK", "NL", "NM"))
def k3mm(NI, NJ, NK, NL, NM):
    A, B, C, D = rand((NI, NK), 0), rand((NK, NJ), 1), rand((NJ, NM), 2), rand((NM, NL), 3)
    return Case([A, B, C, D], [], lambda: A @ B @ C @ D,
                flops=2.0 * NI * (NK * NJ + NJ * NM + NM * NL), signed_zeros=False)


@kernel("atax", {"S": dict(M=4000, N=5000), "M": dict(M=10000, N=12500)},
        lambda M, N: M * N, "n", ("M", "N"))
def atax(M, N):
    A, x = rand((M, N), 0), rand(N, 1)
    return Case([A, x], [], lambda: (A @ x) @ A, flops=4.0 * M * N, signed_zeros=False)


@kernel("bicg", {"S": dict(M=4000, N=5000), "M": dict(M=10000, N=12500)},
        lambda M, N: M * N, "n", ("M", "N"))
def bicg(M, N):
    A, p, r = rand((N, M), 0), rand(M, 1), rand(N, 2)
    return Case([A, p, r], [], lambda: (r @ A, A @ p), flops=4.0 * M * N, signed_zeros=False)


@kernel("mvt", {"S": dict(N=5500), "M": dict(N=11000)}, lambda N: N * N, "n", ("N",))
def mvt(N):
    A, x1, x2, y1, y2 = rand((N, N), 0), rand(N, 1), rand(N, 2), rand(N, 3), rand(N, 4)
    return Case([A, x1, x2, y1, y2], [], lambda: (x1 + A @ y1, x2 + y2 @ A),
                flops=4.0 * N * N, signed_zeros=False)


@kernel("gesummv", {"S": dict(N=2000), "M": dict(N=4000)}, lambda N: N * N, "n", ("N",))
def gesummv(N):
    A, B, x = rand((N, N), 0), rand((N, N), 1), rand(N, 2)
    alpha, beta = 1.5, 1.2
    return Case([A, B, x], [farg(alpha), farg(beta)], lambda: alpha * (A @ x) + beta * (B @ x),
                flops=4.0 * N * N, signed_zeros=False)


@kernel("gemver", {"S": dict(N=1000), "M": dict(N=3000)}, lambda N: N * N, "n", ("N",))
def gemver(N):
    A = rand((N, N), 0)
    u1, v1, u2, v2, w, x, y, z = (rand(N, k) for k in range(1, 9))
    alpha, beta = 1.5, 1.2

    def run():
        A2 = A + np.outer(u1, v1) + np.outer(u2, v2)
        x2 = x + beta * (y @ A2) + z
        w2 = w + alpha * (A2 @ x2)
        return A2, x2, w2

    return Case([A, u1, v1, u2, v2, w, x, y, z], [farg(alpha), farg(beta)], run,
                flops=8.0 * N * N, signed_zeros=False)


@kernel("doitgen", {"S": dict(NR=60, NQ=60, NP=128), "M": dict(NR=110, NQ=125, NP=256)},
        lambda NR, NQ, NP: NR * NQ * NP, "n^1.25", ("NR", "NQ", "NP"), dims=3)
def doitgen(NR, NQ, NP):
    A, C4 = rand((NR, NQ, NP), 0), rand((NP, NP), 1)
    return Case([A, C4], [], lambda: A @ C4, flops=2.0 * NR * NQ * NP * NP, signed_zeros=False)


@kernel("syrk", {"S": dict(M=50, N=70), "M": dict(M=150, N=200)},
        lambda M, N: N * M, "n^1.5", ("M", "N"))
def syrk(M, N):
    A, C = rand((N, M), 0), rand((N, N), 1)
    alpha, beta = 1.5, 1.2
    return Case([A, C], [farg(alpha), farg(beta)],
                lambda: np.tril(beta * C + alpha * (A @ A.T)) + np.triu(C, 1),
                flops=2.0 * N * N * M, signed_zeros=False)


@kernel("syr2k", {"S": dict(M=35, N=50), "M": dict(M=110, N=140)},
        lambda M, N: N * M, "n^1.5", ("M", "N"))
def syr2k(M, N):
    A, B, C = rand((N, M), 0), rand((N, M), 1), rand((N, N), 2)
    alpha, beta = 1.5, 1.2
    return Case([A, B, C], [farg(alpha), farg(beta)],
                lambda: np.tril(beta * C + alpha * (A @ B.T + B @ A.T)) + np.triu(C, 1),
                flops=4.0 * N * N * M, signed_zeros=False)


@kernel("covariance", {"S": dict(M=500, N=600), "M": dict(M=1400, N=1800)},
        lambda M, N: N * M, "n^1.5", ("M", "N"))
def covariance(M, N):
    X = rand((N, M), 0)

    def run():
        d = X - X.mean(axis=0)
        return d.T @ d / (N - 1)

    return Case([X], [], run, flops=2.0 * M * M * N, signed_zeros=False)


@kernel("correlation", {"S": dict(M=500, N=600), "M": dict(M=1400, N=1800)},
        lambda M, N: N * M, "n^1.5", ("M", "N"))
def correlation(M, N):
    X = rand((N, M), 0)
    X[:, ::7] *= 0.01  # columns of standard deviation below 0.1, which count as 1

    def run():
        std = X.std(axis=0)
        std = np.where(std <= 0.1, 1.0, std)
        d = (X - X.mean(axis=0)) / (np.sqrt(N) * std)
        corr = d.T @ d
        return np.where(np.eye(M) == 1, 1.0, corr)

    return Case([X], [], run, flops=2.0 * M * M * N, signed_zeros=False)


# --- stencils and iterations ----------------------------------------------------------------------

def jacobi_1d_numpy(T, A, B):
    A, B = A.copy(), B.copy()
    for _ in range(1, T):
        B[1:-1] = 0.33333 * (A[:-2] + A[1:-1] + A[2:])
        A[1:-1] = 0.33333 * (B[:-2] + B[1:-1] + B[2:])
    return A, B


@kernel("jacobi_1d", {"S": dict(TSTEPS=800, N=3200), "M": dict(TSTEPS=3000, N=12000)},
        lambda TSTEPS, N: N, "n^2", ("TSTEPS", "N"), dims=1)
def jacobi_1d(TSTEPS, N):
    A, B = rand(N, 0), rand(N, 1)
    return Case([A, B], [str(TSTEPS)], lambda: jacobi_1d_numpy(TSTEPS, A, B),
                flops=6.0 * (TSTEPS - 1) * (N - 2))


def jacobi_2d_numpy(T, A, B):
    A, B = A.copy(), B.copy()
    for _ in range(1, T):
        B[1:-1, 1:-1] = 0.2 * (A[1:-1, 1:-1] + A[1:-1, :-2] + A[1:-1, 2:] + A[2:, 1:-1] + A[:-2, 1:-1])
        A[1:-1, 1:-1] = 0.2 * (B[1:-1, 1:-1] + B[1:-1, :-2] + B[1:-1, 2:] + B[2:, 1:-1] + B[:-2, 1:-1])
    return A, B


@kernel("jacobi_2d", {"S": dict(TSTEPS=50, N=150), "M": dict(TSTEPS=80, N=350)},
        lambda TSTEPS, N: N * N, "n^1.25", ("TSTEPS", "N"))
def jacobi_2d(TSTEPS, N):
    A, B = rand((N, N), 0), rand((N, N), 1)
    return Case([A, B], [str(TSTEPS)], lambda: jacobi_2d_numpy(TSTEPS, A, B),
                flops=10.0 * (TSTEPS - 1) * (N - 2) ** 2)


def heat_3d_step(a, b):
    c = a[1:-1, 1:-1, 1:-1]
    b[1:-1, 1:-1, 1:-1] = (0.125 * (a[2:, 1:-1, 1:-1] - 2.0 * c + a[:-2, 1:-1, 1:-1])
                           + 0.125 * (a[1:-1, 2:, 1:-1] - 2.0 * c + a[1:-1, :-2, 1:-1])
                           + 0.125 * (a[1:-1, 1:-1, 2:] - 2.0 * c + a[1:-1, 1:-1, :-2]) + c)


def heat_3d_numpy(T, A, B):
    A, B = A.copy(), B.copy()
    for _ in range(1, T):
        heat_3d_step(A, B)
        heat_3d_step(B, A)
    return A, B


@kernel("heat_3d", {"S": dict(TSTEPS=25, N=25), "M": dict(TSTEPS=50, N=40)},
        lambda TSTEPS, N: N ** 3, "n^1.5", ("TSTEPS", "N"), dims=3)
def heat_3d(TSTEPS, N):
    A = rand((N, N, N), 0)
    B = A.copy()
    return Case([A, B], [str(TSTEPS)], lambda: heat_3d_numpy(TSTEPS, A, B),
                flops=30.0 * (TSTEPS - 1) * (N - 2) ** 3)


def fdtd_2d_numpy(ex, ey, hz, fict):
    ex, ey, hz = ex.copy(), ey.copy(), hz.copy()
    for t in range(len(fict)):
        ey[0, :] = fict[t]
        ey[1:, :] = ey[1:, :] - 0.5 * (hz[1:, :] - hz[:-1, :])
        ex[:, 1:] = ex[:, 1:] - 0.5 * (hz[:, 1:] - hz[:, :-1])
        hz[:-1, :-1] = hz[:-1, :-1] - 0.7 * (ex[:-1, 1:] - ex[:-1, :-1] + ey[1:, :-1] - ey[:-1, :-1])
    return ex, ey, hz


@kernel("fdtd_2d", {"S": dict(TMAX=20, NX=200, NY=220), "M": dict(TMAX=60, NX=400, NY=450)},
        lambda TMAX, NX, NY: NX * NY, "n^1.75", ("TMAX", "NX", "NY"))
def fdtd_2d(TMAX, NX, NY):
    ex, ey, hz, fict = rand((NX, NY), 0), rand((NX, NY), 1), rand((NX, NY), 2), rand(TMAX, 3)
    return Case([ex, ey, hz, fict], [], lambda: fdtd_2d_numpy(ex, ey, hz, fict),
                flops=11.0 * TMAX * NX * NY)


def floyd_warshall_numpy(path):
    for k in range(path.shape[0]):
        path = np.minimum(path, np.add.outer(path[:, k], path[k, :]))
    return path


@kernel("floyd_warshall", {"S": dict(N=200), "M": dict(N=400)}, lambda N: N * N, "n^1.5", ("N",))
def floyd_warshall(N):
    g = np.random.default_rng(0)
    # Edges of length 1 to 9; about a third of the pairs have no edge, which 999 stands for.
    path = g.integers(1, 10, (N, N), dtype=np.int32)
    path[g.random((N, N)) < 0.3] = 999
    return Case([path], [], lambda: floyd_warshall_numpy(path))


def cavity_source(rho, dt, dx, dy, u, v):
    dudx = (u[1:-1, 2:] - u[1:-1, :-2]) / (2 * dx)
    dudy = (u[2:, 1:-1] - u[:-2, 1:-1]) / (2 * dy)
    dvdx = (v[1:-1, 2:] - v[1:-1, :-2]) / (2 * dx)
    dvdy = (v[2:, 1:-1] - v[:-2, 1:-1]) / (2 * dy)
    return rho * (1 / dt * (dudx + dvdy) - dudx * dudx - 2 * dudy * dvdx - dvdy * dvdy)


def cavity_pressure(nit, dx, dy, b, p):
    dx2, dy2 = dx * dx, dy * dy
    den = 2 * (dx2 + dy2)
    for _ in range(nit):
        p[1:-1, 1:-1] = (((p[1:-1, 2:] + p[1:-1, :-2]) * dy2 + (p[2:, 1:-1] + p[:-2, 1:-1]) * dx2) / den
                         - dx2 * dy2 / den * b)
        p[:, -1] = p[:, -2]
        p[0, :] = p[1, :]
        p[:, 0] = p[:, 1]
        p[-1, :] = 0


def cavity_flow_numpy(nt, nit, rho, nu, u, v, p):
    ny, nx = u.shape
    dx, dy = 2 / (nx - 1), 2 / (ny - 1)
    dt = 0.1 / ((nx - 1) * (ny - 1))
    u, v, p = u.copy(), v.copy(), p.copy()
    for _ in range(nt):
        cavity_pressure(nit, dx, dy, cavity_source(rho, dt, dx, dy, u, v), p)
        uc, ue, uw, un, us = u[1:-1, 1:-1], u[1:-1, 2:], u[1:-1, :-2], u[2:, 1:-1], u[:-2, 1:-1]
        vc, ve, vw, vn, vs = v[1:-1, 1:-1], v[1:-1, 2:], v[1:-1, :-2], v[2:, 1:-1], v[:-2, 1:-1]
        u2 = (uc - uc * (dt / dx) * (uc - uw) - vc * (dt / dy) * (uc - us)
              - dt / (2 * rho * dx) * (p[1:-1, 2:] - p[1:-1, :-2])
              + nu * (dt / (dx * dx) * (ue - 2 * uc + uw) + dt / (dy * dy) * (un - 2 * uc + us)))
        v2 = (vc - uc * (dt / dx) * (vc - vw) - vc * (dt / dy) * (vc - vs)
              - dt / (2 * rho * dy) * (p[2:, 1:-1] - p[:-2, 1:-1])
              + nu * (dt / (dx * dx) * (ve - 2 * vc + vw) + dt / (dy * dy) * (vn - 2 * vc + vs)))
        u[1:-1, 1:-1] = u2
        v[1:-1, 1:-1] = v2
        u[0, :], u[:, 0], u[:, -1] = 0, 0, 0
        u[-1, :] = 1
        v[0, :], v[-1, :], v[:, 0], v[:, -1] = 0, 0, 0, 0
    return u, v, p


@kernel("cavity_flow", {"S": dict(ny=61, nx=61, nt=25, nit=5), "M": dict(ny=121, nx=121, nt=50, nit=10)},
        lambda ny, nx, nt, nit: ny * nx, "n^1.75", ("ny", "nx", "nt", "nit"))
def cavity_flow(ny, nx, nt, nit):
    # The fluid starts at rest: NPBench's initialization.
    u, v, p = np.zeros((ny, nx)), np.zeros((ny, nx)), np.zeros((ny, nx))
    rho, nu = 1.0, 0.1
    return Case([u, v, p], [str(nt), str(nit), farg(rho), farg(nu)],
                lambda: cavity_flow_numpy(nt, nit, rho, nu, u, v, p))


# --- deep learning --------------------------------------------------------------------------------

def softmax_numpy(x):
    e = np.exp(x - x.max(axis=-1, keepdims=True))
    return e / e.sum(axis=-1, keepdims=True)


@kernel("softmax", {"S": dict(N=16, H=16, SM=128), "M": dict(N=32, H=8, SM=256)},
        lambda N, H, SM: N * H * SM * SM, "n", ("SM",), dims=2)
def softmax(N, H, SM):
    x = rand((N, H, SM, SM), 0, 0.0, 1.0)
    return Case([x], [], lambda: softmax_numpy(x))


def mlp_numpy(x, w1, b1, w2, b2, w3, b3):
    h = np.maximum(x @ w1 + b1, 0)
    h = np.maximum(h @ w2 + b2, 0)
    return softmax_numpy(h @ w3 + b3)


# Only `S`: at `M`, the weights take 3.2 GB in `float64`.
@kernel("mlp", {"S": dict(C_in=3, N=8, S0=30000, S1=2000, S2=2000)},
        lambda C_in, N, S0, S1, S2: S0 * S1, "n", ("S1", "S2"), dims=1)
def mlp(C_in, N, S0, S1, S2):
    # Weights uniform in [-1, 1) / sqrt(fan-in), so that the activations stay of order 1.
    x = rand((N, C_in), 0)
    w1, b1 = rand((C_in, S0), 1) / math.sqrt(C_in), rand(S0, 2)
    w2, b2 = rand((S0, S1), 3) / math.sqrt(S0), rand(S1, 4)
    w3, b3 = rand((S1, S2), 5) / math.sqrt(S1), rand(S2, 6)
    return Case([w2, x, w1, b1, b2, w3, b3], [], lambda: mlp_numpy(x, w1, b1, w2, b2, w3, b3),
                flops=2.0 * N * (C_in * S0 + S0 * S1 + S1 * S2), signed_zeros=False)


# --- others ---------------------------------------------------------------------------------------

@kernel("go_fast", {"S": dict(N=2000), "M": dict(N=6000)}, lambda N: N * N, "n", ("N",))
def go_fast(N):
    a = rand((N, N), 0, 0.0, 1.0)
    return Case([a], [], lambda: a + np.sum(np.tanh(np.diagonal(a))))


def arc_distance_numpy(t1, p1, t2, p2):
    temp = np.square(np.sin((t2 - t1) / 2)) + np.cos(t1) * np.cos(t2) * np.square(np.sin((p2 - p1) / 2))
    return 2 * np.arctan2(np.sqrt(temp), np.sqrt(1 - temp))


@kernel("arc_distance", {"S": dict(N=100000), "M": dict(N=1000000)}, lambda N: N, "n", ("N",), dims=1)
def arc_distance(N):
    t1, p1, t2, p2 = (rand(N, k, 0.0, 1.0) for k in range(4))
    return Case([t1, p1, t2, p2], [], lambda: arc_distance_numpy(t1, p1, t2, p2))


@kernel("compute", {"S": dict(M=2000, N=2000), "M": dict(M=5000, N=5000)},
        lambda M, N: M * N, "n", ("M", "N"))
def compute(M, N):
    g = np.random.default_rng(0)
    a1, a2 = g.integers(0, 1000, (M, N)), g.integers(0, 1000, (M, N))
    a, b, c = np.int64(4), np.int64(3), np.int64(9)
    return Case([a1, a2], [str(a), str(b), str(c)], lambda: np.clip(a1, 2, 10) * a + a2 * b + c)


def nbody_numpy(nt, dt, G, softening, mass, pos, vel):
    def separations(pos):
        return [pos[:, c:c + 1].T - pos[:, c:c + 1] for c in range(3)]

    def acc(pos):
        dx, dy, dz = separations(pos)
        r2 = dx * dx + dy * dy + dz * dz + softening * softening
        inv_r3 = np.where(r2 > 0, r2 ** -1.5, r2)
        return np.hstack([np.sum(G * (d * inv_r3) * mass.T, axis=1, keepdims=True) for d in (dx, dy, dz)])

    def energy(pos, vel):
        ke = 0.5 * np.sum(mass * np.square(vel))
        dx, dy, dz = separations(pos)
        r = np.sqrt(dx * dx + dy * dy + dz * dz)
        with np.errstate(divide="ignore"):
            inv_r = np.where(r > 0, 1 / r, r)
        pe = G * np.sum(np.triu(-(mass * mass.T) * inv_r, 1))
        return ke, pe

    vel = vel - np.mean(mass * vel, axis=0) / np.mean(mass)
    a = acc(pos)
    ke, pe = np.empty(nt + 1), np.empty(nt + 1)
    ke[0], pe[0] = energy(pos, vel)
    for i in range(nt):
        vel = vel + a * dt / 2
        pos = pos + vel * dt
        a = acc(pos)
        vel = vel + a * dt / 2
        ke[i + 1], pe[i + 1] = energy(pos, vel)
    return ke, pe


# The accelerations are sums along the rows, which NumPy and Numeric compute in the same order, rather
# than products with `mass` as in NPBench: the dynamics is chaotic, and the order in which BLAS sums the
# products moves the energies by 10% after the 250 steps of `M`.
@kernel("nbody", {"S": dict(N=25, tEnd=2.0, dt=0.05), "M": dict(N=50, tEnd=5.0, dt=0.02)},
        lambda N, tEnd, dt: 3 * N, "n^2", ("N",), dims=1)
def nbody(N, tEnd, dt):
    pos, vel = rand((N, 3), 0, 0.0, 1.0), rand((N, 3), 1, 0.0, 1.0)
    mass = np.full((N, 1), 20.0 / N)
    nt, G, softening = math.ceil(tEnd / dt), 1.0, 0.1
    # NumPy's vector loops for powers and square roots differ between processors, and the dynamics
    # turns a difference of one ulp into a relative 3e-11 after the 40 steps of `S` (8% after `M`).
    return Case([pos, vel, mass], [str(nt), farg(dt), farg(G), farg(softening)],
                lambda: nbody_numpy(nt, dt, G, softening, mass, pos, vel), rtol=1e-9)


def azimint_naive_numpy(data, radius, npt):
    rmax = radius.max()
    res = np.empty(npt)
    for i in range(npt):
        r1, r2 = rmax * i / npt, rmax * (i + 1) / npt
        res[i] = data[(r1 <= radius) & (radius < r2)].mean()
    return res


@kernel("azimint_naive", {"S": dict(N=400000, npt=1000), "M": dict(N=4000000, npt=1000)},
        lambda N, npt: N, "n", ("N",), dims=1)
def azimint_naive(N, npt):
    d, radius = rand(N, 0, 0.0, 1.0), rand(N, 1, 0.0, 1.0)
    return Case([d, radius], [str(npt)], lambda: azimint_naive_numpy(d, radius, npt))


def mandelbrot_numpy(xmin, xmax, ymin, ymax, xn, yn, maxiter, horizon):
    cr = np.linspace(xmin, xmax, xn)
    ci = np.linspace(ymin, ymax, yn)[:, None]
    zr, zi = np.zeros((yn, xn)), np.zeros((yn, xn))
    n = np.zeros((yn, xn), dtype=np.int64)
    h2 = horizon * horizon
    for it in range(maxiter):
        inside = zr * zr + zi * zi < h2
        n = np.where(inside, it, n)
        zr, zi = np.where(inside, zr * zr - zi * zi + cr, zr), np.where(inside, 2 * zr * zi + ci, zi)
    n[n == maxiter - 1] = 0
    return zr, zi, n


@kernel("mandelbrot1", {"S": dict(xmin=-1.75, xmax=0.25, XN=125, ymin=-1.0, ymax=1.0, YN=125, maxiter=60,
                              horizon=2.0),
                        "M": dict(xmin=-1.75, xmax=0.25, XN=250, ymin=-1.0, ymax=1.0, YN=250, maxiter=150,
                              horizon=2.0)},
        lambda XN, YN, **_: XN * YN, "n^1.75", ("XN", "YN", "maxiter"))
def mandelbrot1(xmin, xmax, XN, ymin, ymax, YN, maxiter, horizon):
    args = [farg(xmin), farg(xmax), farg(ymin), farg(ymax), str(XN), str(YN), str(maxiter), farg(horizon)]
    return Case([], args, lambda: mandelbrot_numpy(xmin, xmax, ymin, ymax, XN, YN, maxiter, horizon))
