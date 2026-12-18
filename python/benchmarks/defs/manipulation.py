"""Manipulation: reshaping, permuting axes, flipping, joining, splitting, padding and editing
arrays, after NumPy's own benchmarks (`bench_manipulate.py`, `bench_shape_base.py`, `bench_lib.py`).

Numeric's arrays are contiguous values: where NumPy answers with a view (`transpose`, `permute`,
`swapaxes`, `moveaxis`, `flip`, `broadcast_to`, `diagonal`, the pieces of the splits), Numeric
copies the entries. For those the NumPy side is the view followed by its copy (`.copy()`), the same
new arrays as Numeric's, so that the ratio compares the copying loops; `transpose (NumPy view)`
times the view alone, to show what views save. The operations that Numeric does without copying
(`reshape`, `ravel`, `squeeze`, `expand_dims`, `atleast_*d`) are compared with NumPy's views and
declared constant-time.

The copies are measured along the first and the last axis, on square, tall (16 columns) and wide
(16 rows) matrices and on cubes; a few of them (`swapaxes`, `flip`, `concat`) also on `int8` and
`bool` entries, which Numeric stores boxed (in an `Array`), unlike `float64` (in a `FloatArray`),
and `transpose` on `int64`. `numeric-cli` handles no complex data type in these operations (and
only `float64` and `int64` in `reshape`, `expand_dims`, `broadcast_to`, `permute` and
`transpose`), so none is measured.

The operations on a list of arrays (`concat`, `stack`, `vstack`, `hstack`, `dstack`,
`column_stack`, `append`, `insert`) take the paths of their inputs among their arguments, and
`numeric-bench` loads those files at every repetition: until it loads them once, their Numeric
times include reading the `.npy` files, which dominates.
"""

import numpy as np

from .. import data
from ..core import Case, benchmark

LAYOUTS = ("square", "tall", "wide")


def ints(xs):
    """The command-line form of a list of integers."""
    return ",".join(map(str, xs))


def parse(s):
    """The tuple of integers of a command-line list."""
    return tuple(int(x) for x in s.split(","))


def axis_arg(axis):
    return "none" if axis is None else str(axis)


def evenly(length, k):
    """At most `k` distinct positions spread evenly over `range(length)`."""
    if length == 0:
        return []
    return sorted(set(np.linspace(0, length - 1, min(k, length)).astype(int).tolist()))


def shape(n, layout):
    """`data.shape2(n, layout)`, or a cube for the layout `cube`."""
    return data.shape3(n) if layout == "cube" else data.shape2(n, layout)


def multiple(x, k):
    """The least positive multiple of `k` that is at least `x`."""
    return max(k, -(-x // k) * k)


# --- Reshaping, without copying -------------------------------------------------------------------

@benchmark("reshape", complexity="1", to=("1d", "2d"))
def reshape(n, to):
    r = data.side(n)
    a = data.random((r, r)) if to == "1d" else data.random(r * r)
    dims = [-1] if to == "1d" else [r, -1]
    return Case([a], [ints(dims)], lambda: np.reshape(a, dims))


@benchmark("ravel", complexity="1")
def ravel(n):
    a = data.random(data.shape2(n))
    return Case([a], [], lambda: np.ravel(a))


@benchmark("expand_dims", complexity="1", axis=(0, -1))
def expand_dims(n, axis):
    a = data.random(data.shape2(n))
    return Case([a], [str(axis)], lambda: np.expand_dims(a, axis))


@benchmark("squeeze", complexity="1", axes=("none", "0,2"))
def squeeze(n, axes):
    r = data.side(n)
    a = data.random((1, r, 1, r))
    ax = None if axes == "none" else parse(axes)
    return Case([a], [axes], lambda: np.squeeze(a, axis=ax))


@benchmark("atleast_1d", complexity="1")
def atleast_1d(n):
    a = data.random(n)
    return Case([a], [], lambda: np.atleast_1d(a))


@benchmark("atleast_2d", complexity="1")
def atleast_2d(n):
    a = data.random(n)
    return Case([a], [], lambda: np.atleast_2d(a))


@benchmark("atleast_3d", complexity="1")
def atleast_3d(n):
    a = data.random(data.shape2(n))
    return Case([a], [], lambda: np.atleast_3d(a))


# --- Permuting axes: copies -----------------------------------------------------------------------

@benchmark("transpose", complexity="n", layout=LAYOUTS + ("cube",))
def transpose(n, layout):
    a = data.random(shape(n, layout))
    return Case([a], [], lambda: a.T.copy())


@benchmark("transpose", complexity="n", name="transpose (int64)")
def transpose_int64(n):
    a = data.random(data.shape2(n), "int64")
    return Case([a], [], lambda: a.T.copy())


@benchmark("transpose", complexity="n", name="transpose (NumPy view)")
def transpose_view(n):
    a = data.random(data.shape2(n))
    return Case([a], [], lambda: a.T)


@benchmark("permute", complexity="n", axes=("1,0,2", "0,2,1", "2,1,0"))
def permute(n, axes):
    a = data.random(data.shape3(n))
    ax = parse(axes)
    return Case([a], [axes], lambda: np.permute_dims(a, ax).copy())


@benchmark("swapaxes", complexity="n", dtype=("float64", "int8", "bool"), layout=("square", "cube"))
def swapaxes(n, dtype, layout):
    a = data.random(shape(n, layout), dtype)
    a1, a2 = 0, a.ndim - 1
    return Case([a], [str(a1), str(a2)], lambda: np.swapaxes(a, a1, a2).copy())


@benchmark("moveaxis", complexity="n", move=("0>2", "2>0", "1>0"))
def moveaxis(n, move):
    """The first axis of a cube moved to the end, the last one to the front, or the first two
    exchanged."""
    a = data.random(data.shape3(n))
    src, dst = map(int, move.split(">"))
    return Case([a], [str(src), str(dst)], lambda: np.moveaxis(a, src, dst).copy())


# --- Flipping and rolling -------------------------------------------------------------------------

@benchmark("flip", complexity="n", layout=("tall", "wide"), axis=(0, -1, None))
def flip(n, layout, axis):
    a = data.random(data.shape2(n, layout))
    return Case([a], [axis_arg(axis)], lambda: np.flip(a, axis).copy())


@benchmark("flip", complexity="n", name="flip (dtypes)", dtype=("float64", "int8", "bool"),
           axis=(0, -1))
def flip_dtypes(n, dtype, axis):
    a = data.random(data.shape2(n), dtype)
    return Case([a], [str(axis)], lambda: np.flip(a, axis).copy())


@benchmark("roll", complexity="n", axis=(0, -1, None))
def roll(n, axis):
    a = data.random(data.shape2(n))
    shift = (a.size if axis is None else a.shape[axis]) // 3
    return Case([a], [str(shift), axis_arg(axis)], lambda: np.roll(a, shift, axis=axis))


# --- Joining --------------------------------------------------------------------------------------

@benchmark("concat", complexity="n", dtype=("float64", "int8", "bool"), axis=(0, -1))
def concat(n, dtype, axis):
    xs = [data.random(data.shape2(n), dtype, seed) for seed in range(2)]
    return Case(xs, [str(axis)], lambda: np.concat(xs, axis=axis))


@benchmark("stack", complexity="n", axis=(0, -1))
def stack(n, axis):
    xs = [data.random(data.shape2(n), seed=seed) for seed in range(3)]
    return Case(xs, [str(axis)], lambda: np.stack(xs, axis=axis))


def stacked_inputs(n, ndim):
    """Three arrays of `n` entries: 1-dimensional or square."""
    s = n if ndim == 1 else data.shape2(n)
    return [data.random(s, seed=seed) for seed in range(3)]


@benchmark("vstack", complexity="n", ndim=(1, 2))
def vstack(n, ndim):
    xs = stacked_inputs(n, ndim)
    return Case(xs, [], lambda: np.vstack(xs))


@benchmark("hstack", complexity="n", ndim=(1, 2))
def hstack(n, ndim):
    xs = stacked_inputs(n, ndim)
    return Case(xs, [], lambda: np.hstack(xs))


@benchmark("dstack", complexity="n", ndim=(1, 2))
def dstack(n, ndim):
    xs = stacked_inputs(n, ndim)
    return Case(xs, [], lambda: np.dstack(xs))


@benchmark("column_stack", complexity="n", ndim=(1, 2))
def column_stack(n, ndim):
    xs = stacked_inputs(n, ndim)
    return Case(xs, [], lambda: np.column_stack(xs))


@benchmark("append", complexity="n", axis=(0, -1, None))
def append(n, axis):
    a, v = data.random(data.shape2(n), seed=0), data.random(data.shape2(n), seed=1)
    return Case([a, v], [axis_arg(axis)], lambda: np.append(a, v, axis=axis))


@benchmark("tile", complexity="n", reps=("2,1", "1,2", "2,2"))
def tile(n, reps):
    a = data.random(data.shape2(n))
    rs = parse(reps)
    return Case([a], [reps], lambda: np.tile(a, rs))


@benchmark("repeat", complexity="n", axis=(0, -1, None))
def repeat(n, axis):
    a = data.random(data.shape2(n))
    return Case([a], ["2", axis_arg(axis)], lambda: np.repeat(a, 2, axis=axis))


@benchmark("repeat", complexity="n", name="repeat (counts)", axis=(0, -1))
def repeat_counts(n, axis):
    a = data.random(data.shape2(n))
    counts = data.indices(a.shape[axis], 4, seed=1)
    return Case([a], [ints(counts), str(axis)], lambda: np.repeat(a, counts, axis=axis))


# --- Splitting: the pieces are copies -------------------------------------------------------------

def copies(pieces):
    return [p.copy() for p in pieces]


@benchmark("split", complexity="n", axis=(0, -1))
def split(n, axis):
    r = multiple(data.side(n), 4)
    a = data.random((r, r))
    return Case([a], ["n:4", str(axis)], lambda: copies(np.split(a, 4, axis=axis)))


@benchmark("array_split", complexity="n", axis=(0, -1))
def array_split(n, axis):
    a = data.random(data.shape2(n))
    return Case([a], ["n:3", str(axis)], lambda: copies(np.array_split(a, 3, axis=axis)))


def thirds(length):
    return [length // 3, 2 * length // 3]


@benchmark("hsplit", complexity="n")
def hsplit(n):
    a = data.random(data.shape2(n))
    ps = thirds(a.shape[1])
    return Case([a], ["p:" + ints(ps)], lambda: copies(np.hsplit(a, ps)))


@benchmark("vsplit", complexity="n")
def vsplit(n):
    a = data.random(data.shape2(n))
    ps = thirds(a.shape[0])
    return Case([a], ["p:" + ints(ps)], lambda: copies(np.vsplit(a, ps)))


@benchmark("dsplit", complexity="n")
def dsplit(n):
    a = data.random(data.shape3(n))
    ps = thirds(a.shape[2])
    return Case([a], ["p:" + ints(ps)], lambda: copies(np.dsplit(a, ps)))


@benchmark("unstack", complexity="n", layout=("square", "tall"), axis=(0, -1))
def unstack(n, layout, axis):
    a = data.random(data.shape2(n, layout))
    return Case([a], [str(axis)], lambda: copies(np.unstack(a, axis=axis)))


# --- Padding and editing --------------------------------------------------------------------------

@benchmark("pad", complexity="n", mode=("constant", "edge", "reflect", "symmetric", "wrap"))
def pad(n, mode):
    a = data.random(data.shape2(n))
    c = np.array(0.5)
    kw = {"constant_values": c} if mode == "constant" else {}
    return Case([a, c], ["8:8,8:8", mode], lambda: np.pad(a, 8, mode=mode, **kw))


@benchmark("delete", complexity="n", axis=(0, -1, None))
def delete(n, axis):
    a = data.random(data.shape2(n))
    pos = evenly(a.size if axis is None else a.shape[axis], 100)
    obj = np.array(pos, dtype=np.intp)
    return Case([a], [ints(pos), axis_arg(axis)], lambda: np.delete(a, obj, axis=axis))


@benchmark("delete", complexity="n", name="delete (mask)", axis=(0, -1))
def delete_mask(n, axis):
    a = data.random(data.shape2(n))
    mask = data.random(a.shape[axis], "bool", seed=1)
    arg = "m:" + "".join("T" if x else "F" for x in mask)
    return Case([a], [arg, str(axis)], lambda: np.delete(a, mask, axis=axis))


def insert_case(n, axis, values):
    a = data.random(data.shape2(n))
    length = a.size if axis is None else a.shape[axis]
    if values == "one":
        # One row, column or run of entries, at the middle.
        at, v = length // 2, data.random(a.shape[0], seed=1)
        obj = f"s:{at}"
    else:
        # A constant row, column or entry at ten positions.
        at, v = np.array(evenly(length, 10), dtype=np.intp), np.array(0.5)
        obj = "l:" + ints(at)
    return Case([a, v], [obj, axis_arg(axis)], lambda: np.insert(a, at, v, axis=axis))


@benchmark("insert", complexity="n", axis=(0, -1), values=("one", "several"))
def insert(n, axis, values):
    return insert_case(n, axis, values)


# Numeric's `insert` takes a time quadratic in the length of the axis (`insertTable` appends to a
# list at each position, and checks that the positions are distinct at each one): 100 s on 10⁵
# entries flattened, so the flattened case stops at 10⁴.
@benchmark("insert", complexity="n", sizes=(10, 100, 1000, 10**4), name="insert (flattened)",
           values=("one", "several"))
def insert_flat(n, values):
    return insert_case(n, None, values)


def resize_case(n, to, dtype):
    a = data.random(data.shape2(n), dtype)
    r = a.shape[0]
    s = (2 * r, r) if to == "grow" else (max(1, r // 2), r)
    return Case([a], [ints(s)], lambda: np.resize(a, s))


@benchmark("resize", complexity="n", to=("grow", "shrink"))
def resize(n, to):
    """On `int64` entries: see `resize (float64)`."""
    return resize_case(n, to, "int64")


# Numeric's `resize` on `float64` entries takes a time quadratic in the size: it converts the
# `FloatArray` to an `Array` for every entry of the result (1.7 s on 10⁴ entries), so it stops at
# 10⁴.
@benchmark("resize", complexity="n", sizes=(10, 100, 1000, 10**4), name="resize (float64)",
           to=("grow", "shrink"))
def resize_float64(n, to):
    return resize_case(n, to, "float64")


# --- Diagonals and broadcasting -------------------------------------------------------------------

@benchmark("diagonal", complexity="n", axes=("last", "first"))
def diagonal(n, axes):
    """The diagonals of a stack of 16 × 16 matrices, along the last two axes or the first two: `n /
    16` entries."""
    m = max(1, n // 256)
    if axes == "last":
        a, a1, a2 = data.random((m, 16, 16)), 1, 2
    else:
        a, a1, a2 = data.random((16, 16, m)), 0, 1
    return Case([a], ["0", str(a1), str(a2)], lambda: np.diagonal(a, 0, a1, a2).copy())


@benchmark("diag", complexity="n^2", sizes=(10, 100, 1000, 3000), name="diag (vector)")
def diag_vector(n):
    """The square matrix with a vector of `n` entries on its diagonal."""
    v = data.random(n)
    return Case([v], ["0"], lambda: np.diag(v))


@benchmark("diag", complexity="1", name="diag (matrix)", layout=("tall", "wide"))
def diag_matrix(n, layout):
    """The diagonal of a matrix with 16 columns or 16 rows: 16 entries, whatever `n`."""
    a = data.random(data.shape2(n, layout))
    return Case([a], ["0"], lambda: np.diag(a).copy())


@benchmark("broadcast_to", complexity="n", to=("rows", "columns"))
def broadcast_to(n, to):
    """A vector of `n` entries as 4 rows, or as 4 columns."""
    a, s = (data.random(n), (4, n)) if to == "rows" else (data.random((n, 1)), (n, 4))
    return Case([a], [ints(s)], lambda: np.broadcast_to(a, s).copy())
