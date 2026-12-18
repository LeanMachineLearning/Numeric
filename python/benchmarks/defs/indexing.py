"""Indexing and assignment, after NumPy's own benchmarks: `bench_indexing` (basic slicing, fancy
indexing with integer arrays and boolean masks, assignment) and `bench_itemselection` (`take`, `put`
with its modes, `place`). Boolean masks have densities 1%, 50% and 99%.

Numeric's arrays are values without strides. Basic indexing copies the selection, where NumPy
returns a view at no cost: NumPy's side copies it too (`np.array`), to compare the same work. An
assignment returns the updated array, and copies the input first when its buffer is shared, as it is
here (the inputs are kept for the next repetition): NumPy's side assigns into a copy of the input.
So every benchmark takes a time linear in the number `n` of entries of the array, except indexing
one entry.

`ix_` takes any number of arrays, whose files are among its arguments; `numeric-bench` reads them at
the first run only, so that the timing excludes reading files.
"""

import numpy as np

from .. import data
from ..core import Case, benchmark

DENSITIES = (0.01, 0.5, 0.99)



@benchmark("ix_", complexity="n", arrays=(2, 3))
def ix_(n, arrays):
    """`arrays` index vectors of `n / arrays` entries each, reshaped to broadcast against each other.
    NumPy returns views; its side copies them, as Numeric's results are copies."""
    vs = [data.indices(max(1, n // arrays), 1000, seed=k) for k in range(arrays)]
    return Case(vs, [], lambda: [np.array(v) for v in np.ix_(*vs)])


def mask(shape, density, seed=3):
    """A boolean mask with about `density` of its entries true."""
    return np.random.default_rng(seed).random(shape) < density


def matrix(n, dtype="float64", seed=0):
    """A square matrix of about `n` entries."""
    return data.random(data.shape2(n), dtype, seed)


def scalar(dtype, seed=1):
    """A 0-dimensional array of the data type, the value of `fill_*`."""
    return np.asarray(data.random(1, dtype, seed)[0])


def assigned(a, index, v):
    """NumPy's `a[index] = v`, on a copy of `a`."""
    c = a.copy()
    c[index] = v
    return c


def along(axis, ind):
    """The index `[:, …, :, ind]` with `axis` full slices."""
    return (slice(None),) * axis + (ind,)


# --- searching for nonzero entries ----------------------------------------------------------------

@benchmark("nonzero", complexity="n", density=DENSITIES, layout=("1-D", "square"))
def nonzero(n, density, layout):
    m = mask(n if layout == "1-D" else data.shape2(n), density)
    return Case([m], [], lambda: np.nonzero(m))


@benchmark("argwhere", complexity="n", density=DENSITIES)
def argwhere(n, density):
    m = mask(data.shape2(n), density)
    return Case([m], [], lambda: np.argwhere(m))


# --- basic indexing -------------------------------------------------------------------------------

# Basic indices of a square matrix selecting about half of it or more: their command-line form and
# NumPy's.
BASIC = {
    "::2": (slice(None, None, 2),),
    ":, ::2": (slice(None), slice(None, None, 2)),
    "::-1": (slice(None, None, -1),),
    "1:-1, 1:-1": (slice(1, -1), slice(1, -1)),
    "..., None": (Ellipsis, None),
}


@benchmark("index", complexity="n", sel=tuple(BASIC))
def index(n, sel):
    a = matrix(n)
    idx = BASIC[sel]
    return Case([a], [sel], lambda: np.array(a[idx]))


@benchmark("index", complexity="1", name="index (one entry)")
def index_entry(n):
    a = matrix(n)
    i = a.shape[0] // 2
    return Case([a], [f"{i}, {i}"], lambda: a[i, i])


# --- advanced indexing ----------------------------------------------------------------------------

@benchmark("mask_index", complexity="n", density=DENSITIES, target=("1-D", "rows"))
def mask_index(n, density, target):
    """`a[mask]` on a vector, or on the rows of a square matrix. At density 1%, the mask selects no
    row or a few below 10⁵ entries: fixed costs dominate, and the report finds a scaling below
    linear."""
    if target == "1-D":
        a = data.random(n)
        m = mask(n, density)
    else:
        a = matrix(n)
        m = mask(a.shape[0], density)
    return Case([a, m], [], lambda: a[m])


@benchmark("index_array", complexity="n", target=("1-D", "rows", "columns"),
           order=("random", "sorted"))
def index_array(n, target, order):
    """`a[ind]` on a vector, `a[ind]` and `a[:, ind]` on a square matrix, with as many indices as
    the length of the axis (repeats included), in random order or sorted."""
    a = data.random(n) if target == "1-D" else matrix(n)
    axis = 1 if target == "columns" else 0
    ind = data.indices(a.shape[axis], a.shape[axis], seed=1)
    if order == "sorted":
        ind = np.sort(ind)
    return Case([a, ind], [str(axis)], lambda: a[along(axis, ind)])


@benchmark("take", complexity="n", axis=("none", "0", "1"), dtype=("float64", "int8"))
def take(n, axis, dtype):
    """`take` of `n` random positions of a square matrix (`axis=None`), of as many rows as it has of
    a matrix of 16 columns (NumPy's `bench_itemselection.Take`), of as many columns as it has of a
    square matrix."""
    shape = data.shape2(n, "tall" if axis == "0" else "square")
    a = data.random(shape, dtype)
    bound = a.size if axis == "none" else shape[int(axis)]
    ind = data.indices(bound, bound, seed=1)
    ax = None if axis == "none" else int(axis)
    return Case([a, ind], [axis], lambda: np.take(a, ind, axis=ax))


@benchmark("take_along_axis", complexity="n", axis=(0, 1), dtype=("float64", "int64"))
def take_along_axis(n, axis, dtype):
    """A square matrix sorted along an axis by the result of `argsort`, the common use."""
    a = matrix(n, dtype)
    ind = np.argsort(a, axis=axis, kind="stable").astype(np.int64)
    return Case([a, ind], [str(axis)], lambda: np.take_along_axis(a, ind, axis=axis))


@benchmark("multi_index_1", complexity="n", kind=("array", "mask"), position=("first", "last"))
def multi_index_1(n, kind, position):
    """`a[x, ::2]` or `a[::2, x]` on a square matrix, with `x` as many random indices as the length
    of the axis, or a mask of density 50%."""
    a = matrix(n)
    r = a.shape[0]
    x = data.indices(r, r, seed=1) if kind == "array" else mask(r, 0.5)
    every_other = slice(None, None, 2)
    if position == "first":
        cli, idx = "@0, ::2", (x, every_other)
    else:
        cli, idx = "::2, @0", (every_other, x)
    return Case([a, x], [cli], lambda: a[idx])


def point_indices(shape, pattern, seed=1):
    """Integer arrays indexing every axis of an array of the shape: `n` random points (arrays of `n`
    indices each), or the outer product of `side` random indices per axis (arrays of shapes
    `(side, 1, …, 1)`, …, `(side,)`, NumPy's `ix_`); both select about `n` entries."""
    n, d = int(np.prod(shape)), len(shape)
    if pattern == "points":
        return [data.indices(n, s, seed + k) for k, s in enumerate(shape)]
    return [data.indices(s, s, seed + k).reshape((s,) + (1,) * (d - 1 - k))
            for k, s in enumerate(shape)]


def multi_index(n, shape, pattern, dtype="float64"):
    a = data.random(shape, dtype)
    arrs = point_indices(shape, pattern)
    cli = ", ".join(f"@{k}" for k in range(len(arrs)))
    return Case([a, *arrs], [cli], lambda: a[tuple(arrs)])


@benchmark("multi_index_2", complexity="n", pattern=("points", "outer"), dtype=("float64", "int64"))
def multi_index_2(n, pattern, dtype):
    """`a[i, j]` on a square matrix."""
    return multi_index(n, data.shape2(n), pattern, dtype)


@benchmark("multi_index_3", complexity="n", pattern=("points", "outer"))
def multi_index_3(n, pattern):
    """`a[i, j, k]` on a cube."""
    return multi_index(n, data.shape3(n), pattern)


@benchmark("multi_index_4", complexity="n", pattern=("points", "outer"))
def multi_index_4(n, pattern):
    """`a[i, j, k, l]` on a 4-dimensional cube."""
    s = data.side(n, 4)
    return multi_index(n, (s, s, s, s), pattern)


# --- assignment -----------------------------------------------------------------------------------

@benchmark("set_index", complexity="n", sel=("::2", ":, ::2", "1:-1, 1:-1", "0"))
def set_index(n, sel):
    """`a[sel] = v` on a square matrix, with `v` of the shape of the selection (half of the matrix,
    its interior, its first row)."""
    a = matrix(n)
    idx = BASIC.get(sel, (0,))
    v = data.random(a[idx].shape, seed=1)
    return Case([a, v], [sel], lambda: assigned(a, idx, v))


@benchmark("fill_index", complexity="n", sel=("::2", ":, ::2", "1:-1, 1:-1", "0"))
def fill_index(n, sel):
    """`a[sel] = x` on a square matrix, for a scalar `x`."""
    a = matrix(n)
    idx = BASIC.get(sel, (0,))
    x = scalar("float64")
    return Case([a, x], [sel], lambda: assigned(a, idx, x[()]))


@benchmark("set_mask", complexity="n", density=DENSITIES, dtype=("float64", "int64"))
def set_mask(n, density, dtype):
    """`a[mask] = v`, with `v` as many values as the mask selects."""
    a = data.random(n, dtype)
    m = mask(n, density)
    v = data.random(int(m.sum()), dtype, seed=1)
    return Case([a, v, m], [], lambda: assigned(a, m, v))


@benchmark("fill_mask", complexity="n", density=DENSITIES, dtype=("float64", "int64"))
def fill_mask(n, density, dtype):
    """`a[mask] = x`, for a scalar `x`."""
    a = data.random(n, dtype)
    m = mask(n, density)
    x = scalar(dtype)
    return Case([a, x, m], [], lambda: assigned(a, m, x[()]))


def half_positions(a, target):
    """The axis of `target` (the entries of a vector, the rows or the columns of a square matrix),
    and half of its positions, distinct, in random order."""
    axis = 1 if target == "columns" else 0
    m = a.shape[axis]
    return axis, np.random.default_rng(1).permutation(m)[: m // 2].astype(np.int64)


@benchmark("set_index_array", complexity="n", target=("1-D", "rows", "columns"),
           dtype=("float64", "int64"))
def set_index_array(n, target, dtype):
    """`a[ind] = v` on a vector, `a[ind] = v` and `a[:, ind] = v` on a square matrix, for half of
    the positions of the axis and `v` of the shape of the selection."""
    a = data.random(n, dtype) if target == "1-D" else matrix(n, dtype)
    axis, ind = half_positions(a, target)
    idx = along(axis, ind)
    v = data.random(a[idx].shape, dtype, seed=2)
    return Case([a, v, ind], [str(axis)], lambda: assigned(a, idx, v))


@benchmark("fill_index_array", complexity="n", target=("1-D", "rows", "columns"))
def fill_index_array(n, target):
    """`a[ind] = x` on a vector, `a[ind] = x` and `a[:, ind] = x` on a square matrix, for half of
    the positions of the axis and a scalar `x`."""
    a = data.random(n) if target == "1-D" else matrix(n)
    axis, ind = half_positions(a, target)
    idx = along(axis, ind)
    x = scalar("float64")
    return Case([a, x, ind], [str(axis)], lambda: assigned(a, idx, x[()]))


def put_np(a, ind, v, mode):
    c = a.copy()
    np.put(c, ind, v, mode=mode)
    return c


@benchmark("put", complexity="n", mode=("raise", "wrap", "clip"), positions=(10, 1000))
def put(n, mode, positions):
    """`put` of 10 or 1000 values (NumPy's `bench_itemselection.Put`) at random positions: in range
    (negative ones included) for `raise`, up to three times the length for `wrap`, up to twice for
    `clip`. `numeric-cli` takes the positions as a command-line argument, which Numeric parses in
    each repetition. With 1000 positions, their cost (about 0.3 µs each, parsing included) dominates
    below 10⁵ entries, and the report finds a scaling below linear."""
    a = data.random(n)
    lo, hi = {"raise": (-n, n), "wrap": (-3 * n, 3 * n), "clip": (-n, 2 * n)}[mode]
    ind = np.random.default_rng(1).integers(lo, hi, positions, dtype=np.int64)
    v = data.random(positions, seed=2)
    return Case([a, v], [",".join(map(str, ind)), mode], lambda: put_np(a, ind, v, mode))


def place_np(a, m, v):
    c = a.copy()
    np.place(c, m, v)
    return c


@benchmark("place", complexity="n", density=DENSITIES, dtype=("float64", "int64"))
def place(n, density, dtype):
    """`place` of 100 values, repeated over the positions of the mask."""
    a = data.random(n, dtype)
    m = mask(n, density)
    v = data.random(100, dtype, seed=1)
    return Case([a, m, v], [], lambda: place_np(a, m, v))
