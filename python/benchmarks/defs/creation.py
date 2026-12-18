"""Creation and utility functions: ranges, constant arrays, triangles, grids, broadcasting and
differences, after NumPy's own benchmarks (`bench_creation.py`: `meshgrid`, `arange`, `linspace`;
`bench_core.py`).

The functions without an input array create `n` entries (`identity` a square matrix: its sizes are
perfect squares), so that the entries recorded for them, `n`, are the entries created.

NumPy leaves the entries of `empty` and `empty_like` unspecified, while Numeric fills them with
zeros (`COVERAGE.md`): their NumPy side is `zeros` and `zeros_like`, whose results are fixed, and
which `calloc` makes about as cheap as `empty`.

`meshgrid`, `broadcast_arrays` and `diff` take the paths of their inputs among their arguments, and
`numeric-bench` loads those files at every repetition: until it loads them once, their Numeric
times include reading the `.npy` files, which dominates. `broadcast_arrays` returns views in NumPy
and copies in Numeric: its NumPy side copies the views, as `manipulation.py` does.
"""

import struct

import numpy as np

from .. import data
from ..core import SIZES, Case, benchmark

# The perfect squares nearest the default sizes.
SQUARES = tuple(data.side(n) ** 2 for n in SIZES)


def scalar_arg(x):
    """The command-line form of a Python integer or float: `i:N`, or `f:BITS` for the bits of the
    `float64`, so that it passes exactly."""
    if isinstance(x, int):
        return f"i:{x}"
    return "f:" + str(struct.unpack("<Q", struct.pack("<d", float(x)))[0])


# --- Ranges ---------------------------------------------------------------------------------------

@benchmark("arange", complexity="n", dtype=("int64", "float64"))
def arange(n, dtype):
    if dtype == "int64":
        start, stop, step = 0, n, 1
    else:
        start, stop, step = 0.0, 0.5 * n, 0.5
    return Case([], [scalar_arg(start), scalar_arg(stop), scalar_arg(step), "none"],
                lambda: np.arange(start, stop, step))


@benchmark("linspace", complexity="n", dtype=("float64", "float32"))
def linspace(n, dtype):
    a, b = np.dtype(dtype).type(-3.5), np.dtype(dtype).type(7.25)
    return Case([], [scalar_arg(float(a)), scalar_arg(float(b)), str(n), "true", dtype],
                lambda: np.linspace(a, b, n))


@benchmark("logspace", complexity="n", base=(10.0, 2.0))
def logspace(n, base):
    """Calls `power`: within a few ULPs of NumPy, which the default relative tolerance accepts."""
    return Case([], [scalar_arg(0.0), scalar_arg(3.0), str(n), "true", scalar_arg(base)],
                lambda: np.logspace(0.0, 3.0, n, base=base))


@benchmark("geomspace", complexity="n")
def geomspace(n):
    """Calls `log10` and `power`, as `logspace`."""
    return Case([], [scalar_arg(1.0), scalar_arg(1000.0), str(n), "true"],
                lambda: np.geomspace(1.0, 1000.0, n))


# --- Constant arrays ------------------------------------------------------------------------------

@benchmark("identity", complexity="n", sizes=SQUARES)
def identity(n):
    r = data.side(n)
    return Case([], [str(r)], lambda: np.identity(r))


@benchmark("empty", complexity="n", dtype=("float64", "int8", "bool"))
def empty(n, dtype):
    return Case([], [str(n), dtype], lambda: np.zeros(n, dtype))


@benchmark("empty_like", complexity="n", dtype=("float64", "int8"))
def empty_like(n, dtype):
    a = data.random(n, dtype)
    return Case([a], [], lambda: np.zeros_like(a))


@benchmark("zeros_like", complexity="n", dtype=("float64", "int8", "bool"))
def zeros_like(n, dtype):
    a = data.random(n, dtype)
    return Case([a], [], lambda: np.zeros_like(a))


@benchmark("ones_like", complexity="n", dtype=("float64", "int8", "bool"))
def ones_like(n, dtype):
    a = data.random(n, dtype)
    return Case([a], [], lambda: np.ones_like(a))


@benchmark("full_like", complexity="n", dtype=("float64", "int8", "bool"))
def full_like(n, dtype):
    a = data.random(n, dtype)
    v = np.array(True if dtype == "bool" else 7, dtype=dtype)
    return Case([a, v], [], lambda: np.full_like(a, v[()]))


# --- Triangles ------------------------------------------------------------------------------------

def triangle_input(n, layout, dtype):
    """A square matrix, or a stack of 16 × 16 matrices."""
    s = data.shape2(n) if layout == "square" else (max(1, n // 256), 16, 16)
    return data.random(s, dtype)


@benchmark("tril", complexity="n", layout=("square", "stack"), dtype=("float64", "bool"))
def tril(n, layout, dtype):
    a = triangle_input(n, layout, dtype)
    return Case([a], ["0"], lambda: np.tril(a))


@benchmark("triu", complexity="n", layout=("square", "stack"), dtype=("float64", "bool"))
def triu(n, layout, dtype):
    a = triangle_input(n, layout, dtype)
    return Case([a], ["1"], lambda: np.triu(a, 1))


# --- Grids, broadcasting and differences ----------------------------------------------------------

@benchmark("meshgrid", complexity="n^2", sizes=(10, 100, 1000, 3162), indexing=("xy", "ij"))
def meshgrid(n, indexing):
    """Two vectors of `n` entries: two `n × n` grids."""
    xs = [data.random(n, seed=seed) for seed in range(2)]
    return Case(xs, [indexing], lambda: np.meshgrid(*xs, indexing=indexing))


@benchmark("broadcast_arrays", complexity="n", other=("row", "column"))
def broadcast_arrays(n, other):
    """A square matrix with a row or a column of the same length: two square matrices."""
    a = data.random(data.shape2(n))
    r = a.shape[0]
    b = data.random(r if other == "row" else (r, 1), seed=1)
    return Case([a, b], [], lambda: [x.copy() for x in np.broadcast_arrays(a, b)])


@benchmark("diff", complexity="n", axis=(0, -1), order=(1, 2))
def diff(n, axis, order):
    a = data.random(data.shape2(n))
    return Case([a], [str(order), str(axis), "none", "none"],
                lambda: np.diff(a, n=order, axis=axis))
