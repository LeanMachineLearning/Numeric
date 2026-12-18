"""Reductions and scans along each axis, on square, tall and wide matrices, after NumPy's
`bench_reduce.py`: sums, products, extrema and their positions, `count_nonzero`, the cumulative sums
and products, and the variants with a `dtype`.

Where a reduction runs is the parameter `where`: `layout/axis` for an axis of a matrix of
`data.shape2` (`tall` has 16 columns, `wide` 16 rows), `all` for all the axes of a square matrix,
`cube/1` for the middle axis of a cube, `flat` for a 1-dimensional array. The float64 benchmarks of
`max` and `argmax` run on all of them, the other reductions on a few. The data-type grids
(`data.GRID`) reduce 1-dimensional arrays, as NumPy's `MinMax` and `ArgMax` benchmarks do.

`place`, `axis_arg` and the lists of places serve `statistics.py` too.
"""

import numpy as np

from .. import data
from ..core import Case, benchmark

# The places of a reduction: all of them, the usual subsets, and those of the scans (which need an
# axis on matrices).
FULL = ("square/0", "square/-1", "tall/0", "tall/-1", "wide/0", "wide/-1", "all", "cube/1")
STANDARD = ("square/0", "square/-1", "tall/-1", "all")
SHORT = ("square/0", "square/-1", "all")
SCANS = ("square/0", "square/-1", "tall/-1", "flat")

# The sizes of the reductions on matrices: a matrix of 10 entries says little about its axes.
RSIZES = (10**3, 10**5, 10**7)


def place(n, where):
    """The shape of the input of about `n` entries and the axis (`None` for all) of `where`."""
    if where == "all":
        return data.shape2(n), None
    if where == "flat":
        return (n,), None
    layout, axis = where.split("/")
    shape = data.shape3(n) if layout == "cube" else data.shape2(n, layout)
    return shape, int(axis)


def axis_arg(axis):
    """The command-line form of an axis, or of all axes."""
    return "none" if axis is None else str(axis)


def cast_pair(cast):
    """The source data type and the `dtype` (`None` for NumPy's default) of `source>dtype`."""
    src, dt = cast.split(">")
    return src, None if dt == "none" else dt


def with_zeros(a, fraction=0.5, seed=2):
    """A copy of `a` with about `fraction` of its entries replaced by zero (for `count_nonzero`)."""
    b = a.copy()
    b[np.random.default_rng(seed).random(a.shape) < fraction] = 0
    return b


@benchmark("sum", complexity="n", dtype=("float64", "int64"), axis=(0, 1, None),
           layout=("square", "tall", "wide"))
def sum(n, dtype, axis, layout):
    a = data.random(data.shape2(n, layout), dtype)
    return Case([a], ["none" if axis is None else str(axis), "false"], lambda: np.sum(a, axis=axis))


# --- sums and products with a `dtype` -------------------------------------------------------------

@benchmark("sum_dtype", complexity="n", name="sum (dtype grid)", dtype=data.GRID)
def sum_grid(n, dtype):
    # NumPy's default accumulation: narrow integers and booleans in int64.
    a = data.random(n, dtype)
    return Case([a], ["none", "false", "none"], lambda: np.sum(a))


@benchmark("sum_dtype", complexity="n", sizes=RSIZES, name="sum (dtype=)",
           cast=("float32>float64",), where=("square/-1", "all"))
def sum_cast(n, cast, where):
    # NumPy casts through its buffer, in pieces of 8192 entries.
    src, dt = cast_pair(cast)
    shape, axis = place(n, where)
    a = data.random(shape, src)
    return Case([a], [axis_arg(axis), "false", dt or "none"],
                lambda: np.sum(a, axis=axis, dtype=dt))


@benchmark("prod", complexity="n", sizes=RSIZES, name="prod", dtype=("float64", "int64"),
           where=SHORT)
def prod_axes(n, dtype, where):
    # Floats in [-1, 1): the products of long fibers reach zero after a few hundred entries.
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "false"], lambda: np.prod(a, axis=axis))


@benchmark("prod_dtype", complexity="n", sizes=RSIZES, name="prod (dtype=)",
           cast=("int8>none", "float32>float64"), where=("square/0", "all"))
def prod_cast(n, cast, where):
    src, dt = cast_pair(cast)
    shape, axis = place(n, where)
    a = data.random(shape, src)
    return Case([a], [axis_arg(axis), "false", dt or "none"],
                lambda: np.prod(a, axis=axis, dtype=dt))


# --- extrema and their positions ------------------------------------------------------------------

@benchmark("max", complexity="n", sizes=RSIZES, name="max", where=FULL)
def max_axes(n, where):
    shape, axis = place(n, where)
    a = data.random(shape)
    return Case([a], [axis_arg(axis), "false"], lambda: np.max(a, axis=axis))


@benchmark("max", complexity="n", name="max (dtype grid)", dtype=data.GRID)
def max_grid(n, dtype):
    a = data.random(n, dtype)
    return Case([a], ["none", "false"], lambda: np.max(a))


@benchmark("min", complexity="n", sizes=RSIZES, name="min", dtype=("float64", "int64"),
           where=SHORT)
def min_axes(n, dtype, where):
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "false"], lambda: np.min(a, axis=axis))


@benchmark("argmax", complexity="n", sizes=RSIZES, name="argmax", where=FULL)
def argmax_axes(n, where):
    shape, axis = place(n, where)
    a = data.random(shape)
    return Case([a], [axis_arg(axis), "false"], lambda: np.argmax(a, axis=axis))


@benchmark("argmax", complexity="n", name="argmax (dtype grid)", dtype=data.GRID)
def argmax_grid(n, dtype):
    a = data.random(n, dtype)
    return Case([a], ["none", "false"], lambda: np.argmax(a))


@benchmark("argmin", complexity="n", sizes=RSIZES, name="argmin", dtype=("float64", "int64"),
           where=SHORT)
def argmin_axes(n, dtype, where):
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "false"], lambda: np.argmin(a, axis=axis))


@benchmark("count_nonzero", complexity="n", sizes=RSIZES, name="count_nonzero",
           dtype=("float64", "bool"), where=SHORT)
def count_nonzero_axes(n, dtype, where):
    # Half zeros for floats; booleans are fair coins.
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    a = a if dtype == "bool" else with_zeros(a)
    return Case([a], [axis_arg(axis), "false"],
                lambda: np.asarray(np.count_nonzero(a, axis=axis), dtype=np.int64))


# --- cumulative sums and products -----------------------------------------------------------------

@benchmark("cumulative_sum", complexity="n", sizes=RSIZES, name="cumulative_sum",
           dtype=("float64", "int64"), where=SCANS)
def cumulative_sum_axes(n, dtype, where):
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "false"], lambda: np.cumulative_sum(a, axis=axis))


@benchmark("cumulative_prod", complexity="n", sizes=RSIZES, name="cumulative_prod",
           dtype=("float64", "int64"), where=("square/0", "square/-1", "flat"))
def cumulative_prod_axes(n, dtype, where):
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "false"], lambda: np.cumulative_prod(a, axis=axis))


@benchmark("cumulative_sum_dtype", complexity="n", sizes=RSIZES, name="cumulative_sum (dtype=)",
           cast=("int8>none", "float32>float64"))
def cumulative_sum_cast(n, cast):
    src, dt = cast_pair(cast)
    a = data.random(n, src)
    return Case([a], ["none", "false", dt or "none"], lambda: np.cumulative_sum(a, dtype=dt))


@benchmark("cumulative_prod_dtype", complexity="n", sizes=RSIZES, name="cumulative_prod (dtype=)",
           cast=("int8>none", "float32>float64"))
def cumulative_prod_cast(n, cast):
    src, dt = cast_pair(cast)
    a = data.random(n, src)
    return Case([a], ["none", "false", dt or "none"], lambda: np.cumulative_prod(a, dtype=dt))
