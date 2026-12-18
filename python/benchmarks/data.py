"""Inputs of the benchmarks, generated from fixed seeds so that every run measures the same data."""

import math

import numpy as np

FLOATS = ("float64", "float32")
INTS = ("int64", "int32", "int8", "uint8")
COMPLEX = ("complex128", "complex64")
# The data types of the elementwise and reduction grids, after NumPy's own benchmarks.
GRID = ("float64", "float32", "int64", "int8", "bool", "complex128")


def side(n, dims=2):
    """The side of a `dims`-dimensional cube of about `n` entries."""
    return max(1, round(n ** (1 / dims)))


def shape2(n, layout="square"):
    """A 2-dimensional shape of about `n` entries: `square`, `tall` (16 columns) or `wide` (16
    rows), as NumPy's benchmarks vary the length of the inner axis."""
    if layout == "square":
        r = side(n)
        return (r, r)
    if layout == "tall":
        return (max(1, n // 16), 16)
    if layout == "wide":
        return (16, max(1, n // 16))
    raise ValueError(layout)


def shape3(n):
    """A cube of about `n` entries."""
    c = side(n, 3)
    return (c, c, c)


def random(shape, dtype="float64", seed=0, low=-1.0, high=1.0):
    """Random entries: uniform in `[low, high)` for floats (both parts for complex numbers), uniform
    in `[-1000, 1000]` for integers (cut to the range of the type), fair booleans."""
    dt = np.dtype(dtype)
    g = np.random.default_rng(seed)
    if dt.kind == "f":
        return g.uniform(low, high, shape).astype(dt)
    if dt.kind == "c":
        return (g.uniform(low, high, shape) + 1j * g.uniform(low, high, shape)).astype(dt)
    if dt.kind == "b":
        return g.random(shape) < 0.5
    info = np.iinfo(dt)
    lo, hi = max(info.min, -1000), min(info.max, 1000)
    return g.integers(lo, hi, shape, dtype=dt, endpoint=True)


def positive(shape, dtype="float64", seed=0):
    """Random entries in `[0.5, 2)` (for `log`, `sqrt`, divisions); in `[1, 100]` for integers."""
    dt = np.dtype(dtype)
    if dt.kind in "iu":
        return np.random.default_rng(seed).integers(1, 100, shape, dtype=dt, endpoint=True)
    return random(shape, dtype, seed, 0.5, 2.0)


# The orders of the data for sorting and searching, after NumPy's `bench_function_base.Sort`.
ORDERS = ("random", "sorted", "reversed", "equal", "blocks")


def ordered(n, dtype="float64", order="random", seed=0):
    """`n` entries in the given order: `random`, `sorted`, `reversed`, all `equal`, or sorted
    `blocks` of 100 entries in random order."""
    a = random(n, dtype, seed)
    if order == "random":
        return a
    if order == "sorted":
        return np.sort(a)
    if order == "reversed":
        return np.sort(a)[::-1].copy()
    if order == "equal":
        return np.full(n, a[0] if n else 0, dtype=a.dtype)
    if order == "blocks":
        b = a.copy()
        for k in range(0, n, 100):
            b[k:k + 100] = np.sort(b[k:k + 100])
        return b
    raise ValueError(order)


def with_nans(a, fraction=0.1, seed=1):
    """A copy of the float array `a` with about `fraction` of its entries replaced by NaN."""
    b = a.copy()
    mask = np.random.default_rng(seed).random(a.shape) < fraction
    b[mask] = np.nan
    return b


def few_values(n, k, dtype="float64", seed=0):
    """`n` entries drawn from `k` distinct values (for `unique`, `isin`, `bincount`)."""
    g = np.random.default_rng(seed)
    return g.integers(0, max(k, 1), n).astype(dtype)


def indices(n, bound, seed=0):
    """`n` random `int64` indices in `[0, bound)`."""
    return np.random.default_rng(seed).integers(0, max(bound, 1), n, dtype=np.int64)


def sqrt_int(n):
    return math.isqrt(n)
