"""Differential tests of `Numeric.NDArray.Creation` and `Numeric.NDArray.Utility`: arange, linspace,
meshgrid, tril, triu, empty, empty_like, full_like, zeros_like, ones_like, diff and
broadcast_arrays."""

import math
import os
import struct
import tempfile

import numpy as np
import pytest
from hypothesis import assume, example, given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import Rejected, assert_same, check, run_lean
from test_keywords import numpy_call
from harness_multi import check_multi
from strategies import ALL_DTYPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=4)
# NumPy's arange and linspace build arrays of any length: the tests keep them short.
MAX_LENGTH = 2000


def any_arrays(shape):
    return DTYPES.flatmap(lambda dt: arrays(dt, shape))


def scalar_arg(x):
    """The command-line form of a Python integer or float: `i:N` or `f:BITS`."""
    if isinstance(x, (int, np.integer)) and not isinstance(x, bool):
        return f"i:{int(x)}"
    return "f:" + str(struct.unpack("<Q", struct.pack("<d", float(x)))[0])


def no_zero_division(f):
    """NumPy raises `ZeroDivisionError` for a zero step, which the harness does not expect."""
    def g():
        try:
            return f()
        except ZeroDivisionError as e:
            raise ValueError(str(e)) from e
    return g


# --- arange --------------------------------------------------------------------------------------

def arange_length(start, stop, step):
    """The length NumPy computes (`_calc_length`), or `None` if NumPy raises."""
    try:
        d = stop - start
        v = d / step
    except (ZeroDivisionError, OverflowError):
        return None
    if v == 0 and d != 0:
        return 0 if math.copysign(1.0, v) < 0 else 1
    if math.isnan(v):
        return None
    c = math.ceil(v) if math.isfinite(v) else None
    if c is None or not (-2.0**63 <= c <= 2.0**63):
        return None
    return max(c, 0)


def check_arange(start, stop, step, dtype):
    n = arange_length(start, stop, step)
    # Lengths NumPy accepts but cannot allocate are not tested.
    assume(n is None or n <= MAX_LENGTH)
    check("arange", [], [scalar_arg(start), scalar_arg(stop), scalar_arg(step),
                         "none" if dtype is None else np.dtype(dtype).name],
          no_zero_division(lambda: np.arange(start, stop, step, dtype=dtype)))


INT64S = st.integers(-(2**63), 2**63 - 1)
SMALL_INTS = st.integers(-50, 50)


@given(st.one_of(SMALL_INTS, INT64S), st.one_of(SMALL_INTS, INT64S),
       st.one_of(SMALL_INTS, st.integers(-5, 5), INT64S),
       st.sampled_from([None, np.int64, np.float64, np.float32]))
@example(0, 2**62 + 1, 2**62, None)  # the length is the ceiling of the rounded quotient: 1
@example(-(2**62), 2**62, 1, None)  # a length of 2 ** 63: NumPy returns an empty array
@example(-(2**63), 2**63 - 1, 1, None)  # a length beyond 2 ** 63
@example(5, 5, 0, None)
@example(10, 0, -3, None)
def test_arange_int(start, stop, step, dtype):
    if dtype == np.float32:
        # NumPy converts `start` and `start + step` to float32 through float64, rounding twice;
        # Numeric rounds once. They differ only beyond 2 ** 53.
        assume(abs(start) <= 2**53 and abs(start + step) <= 2**53)
    check_arange(start, stop, step, dtype)


@given(st.integers(-100, 100), st.integers(-100, 100), st.integers(-20, 20),
       st.sampled_from([np.int8, np.int16, np.int32, np.uint8, np.uint16, np.uint32, np.uint64]))
def test_arange_int_narrow(start, stop, step, dtype):
    # NumPy rejects a start or a second entry out of the range of the data type (OverflowError);
    # Numeric wraps them around. The later entries wrap around in both.
    info = np.iinfo(dtype)
    assume(info.min <= start <= info.max and info.min <= start + step <= info.max)
    check_arange(start, stop, step, dtype)


FLOATS = st.one_of(
    st.integers(-50, 50).map(float),
    st.floats(-1e3, 1e3, allow_nan=False, allow_infinity=False),
    st.sampled_from([0.0, -0.0, 0.1, 0.3, -0.7, 1e-300, 5e-324, 1e300, math.inf, -math.inf,
                     math.nan]),
    st.floats(allow_nan=True, allow_infinity=True, width=64),
)


@given(FLOATS, FLOATS, FLOATS, st.sampled_from([None, np.float64, np.float32]))
@example(0.0, 1.0, math.inf, None)
@example(0.0, -1.0, math.inf, None)
@example(0.0, 1e-300, 1e300, None)
@example(0.0, math.nan, 1.0, None)
@example(0.0, math.inf, 1.0, None)
@example(0.0, 0.0, 0.0, None)
@example(0.0, 1.0, -0.0, None)
@example(0.1, 1.0, 0.1, None)
@example(0.1, 1.0, 0.1, np.float32)
@example(1.0, -1.0, -0.1, None)
def test_arange_float(start, stop, step, dtype):
    check_arange(start, stop, step, dtype)


@given(st.one_of(SMALL_INTS, FLOATS), st.one_of(SMALL_INTS, FLOATS),
       st.one_of(st.integers(-5, 5), FLOATS))
def test_arange_mixed(start, stop, step):
    # Integers mixed with floats: Python converts the integers to floats.
    check_arange(start, stop, step, None)


@given(st.floats(-100, 100), st.floats(-100, 100), st.floats(-10, 10),
       st.sampled_from([np.int64, np.int32]))
def test_arange_float_to_int(start, stop, step, dtype):
    # Floats to an integer data type: NumPy truncates `start` and `start + step`.
    check_arange(start, stop, step, dtype)


# --- linspace ------------------------------------------------------------------------------------

LINSPACE_FLOATS = st.one_of(
    st.integers(-100, 100).map(float),
    st.floats(-1e6, 1e6, allow_nan=False, allow_infinity=False),
    st.sampled_from([0.0, -0.0, 5e-324, -5e-324, 1e-320, 1e300, -1e308, 1.7e308, math.inf,
                     -math.inf, math.nan]),
    st.floats(allow_nan=True, allow_infinity=True, width=64),
)


def linspace_args(start, stop, num, endpoint, dtype):
    return [scalar_arg(start), scalar_arg(stop), num, "true" if endpoint else "false", dtype]


@given(LINSPACE_FLOATS, LINSPACE_FLOATS, st.integers(-1, 60), st.booleans())
@example(0.0, 5e-324, 10, True)  # the step underflows to 0
@example(0.0, math.inf, 1, True)  # 0 * inf is NaN
@example(1.0, 2.0, 0, True)
@example(1.0, 2.0, 1, False)
@example(-0.0, 1.0, 5, True)
def test_linspace(start, stop, num, endpoint):
    with np.errstate(all="ignore"):
        check("linspace", [], linspace_args(start, stop, num, endpoint, "float64"),
              lambda: np.linspace(start, stop, num, endpoint=endpoint))


@given(LINSPACE_FLOATS, LINSPACE_FLOATS, st.integers(0, 60), st.booleans())
@example(0.0, 1e-44, 10, True)  # the step underflows to 0 in float32
def test_linspace_float32(start, stop, num, endpoint):
    with np.errstate(all="ignore"):
        a, b = np.float32(start), np.float32(stop)
        check("linspace", [], linspace_args(float(a), float(b), num, endpoint, "float32"),
              lambda: np.linspace(a, b, num, endpoint=endpoint))


# --- meshgrid and broadcast_arrays ---------------------------------------------------------------

@st.composite
def mesh_inputs(draw):
    dt = draw(DTYPES)
    n = draw(st.integers(0, 4))
    shapes = st.one_of(hnp.array_shapes(min_dims=1, max_dims=1, min_side=0, max_side=4),
                       SMALL_SHAPES)
    return [draw(arrays(dt, draw(shapes))) for _ in range(n)], draw(st.sampled_from(["xy", "ij"]))


@given(mesh_inputs())
def test_meshgrid(xs_ix):
    xs, ix = xs_ix
    check_multi("meshgrid", xs, [ix], lambda: np.meshgrid(*xs, indexing=ix))


@st.composite
def broadcast_inputs(draw):
    dt = draw(DTYPES)
    n = draw(st.integers(0, 4))
    if draw(st.booleans()):
        shapes = draw(hnp.mutually_broadcastable_shapes(num_shapes=max(n, 1), max_dims=4,
                                                        max_side=4)).input_shapes[:n]
    else:
        shapes = [draw(SMALL_SHAPES) for _ in range(n)]
    return [draw(arrays(dt, s)) for s in shapes]


@given(broadcast_inputs())
def test_broadcast_arrays(xs):
    check_multi("broadcast_arrays", xs, [], lambda: np.broadcast_arrays(*xs))


# --- tril and triu -------------------------------------------------------------------------------

@given(hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=5).flatmap(any_arrays),
       st.integers(-6, 6))
def test_tril(a, k):
    check("tril", [a], [k], lambda: np.tril(a, k))


@given(hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=5).flatmap(any_arrays),
       st.integers(-6, 6))
def test_triu(a, k):
    check("triu", [a], [k], lambda: np.triu(a, k))


# --- empty, empty_like, full_like, zeros_like, ones_like -----------------------------------------

def assert_shape_dtype(got, expected):
    """NumPy leaves the entries of `empty` unspecified: only the shape and the data type count."""
    assert got.dtype == expected.dtype, (got.dtype, expected.dtype)
    assert got.shape == expected.shape, (got.shape, expected.shape)


@given(SMALL_SHAPES, DTYPES)
def test_empty(shape, dtype):
    got = run_lean("empty", [], [",".join(map(str, shape)), np.dtype(dtype).name])
    assert_shape_dtype(got, np.empty(shape, dtype=dtype))


@given(SMALL_SHAPES.flatmap(any_arrays))
def test_empty_like(a):
    assert_shape_dtype(run_lean("empty_like", [a]), np.empty_like(a))


@given(SMALL_SHAPES.flatmap(any_arrays))
def test_zeros_like(a):
    check("zeros_like", [a], [], lambda: np.zeros_like(a))


@given(SMALL_SHAPES.flatmap(any_arrays))
def test_ones_like(a):
    check("ones_like", [a], [], lambda: np.ones_like(a))


@given(DTYPES.flatmap(lambda dt: st.tuples(SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)),
                                           arrays(dt, ()))))
def test_full_like(a_v):
    a, v = a_v
    check("full_like", [a, v], [], lambda: np.full_like(a, v[()]))


# --- diff ----------------------------------------------------------------------------------------

def run_diff(a, n, axis, prepend, append):
    """`numeric-cli diff`, whose inputs are paths given among its arguments."""
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for k, x in enumerate([a, prepend, append]):
            if x is None:
                paths.append("none")
            else:
                p = os.path.join(d, f"arg{k}.npy")
                np.save(p, x)
                paths.append(p)
        return run_lean("diff", [], [paths[0], n, axis, paths[1], paths[2]])


def edge_arrays(dt, shape, axis):
    """`None`, a scalar, an array that fits along `axis`, or an arbitrary array."""
    nd = len(shape)
    choices = [st.none(), arrays(dt, ()), SMALL_SHAPES.flatmap(lambda s: arrays(dt, s))]
    if -nd <= axis < nd:
        ax = axis % nd
        choices.append(st.integers(0, 3).flatmap(
            lambda m: arrays(dt, shape[:ax] + (m,) + shape[ax + 1:])))
    return st.one_of(*choices)


@st.composite
def diff_inputs(draw):
    dt = draw(DTYPES)
    a = draw(SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)))
    axis = draw(st.integers(-a.ndim - 1, a.ndim))
    n = draw(st.integers(-1, 4))
    with_edges = draw(st.booleans())
    prepend = draw(edge_arrays(dt, a.shape, axis)) if with_edges else None
    append = draw(edge_arrays(dt, a.shape, axis)) if with_edges else None
    return a, n, axis, prepend, append


@given(diff_inputs())
def test_diff(inputs):
    a, n, axis, prepend, append = inputs
    kwargs = {}
    if prepend is not None:
        kwargs["prepend"] = prepend
    if append is not None:
        kwargs["append"] = append
    try:
        with np.errstate(all="ignore"):
            expected = np.asarray(np.diff(a, n=n, axis=axis, **kwargs))
    except (ValueError, IndexError, TypeError, np.exceptions.AxisError):
        with pytest.raises(Rejected):
            run_diff(a, n, axis, prepend, append)
        return
    assert_same(run_diff(a, n, axis, prepend, append), expected)


# --- logspace, geomspace, identity ----------------------------------------------------------------

SPACE_FLOATS = st.one_of(st.floats(-50, 50), st.sampled_from([0.0, -0.0, 1.0, -1.0, 1e-300, 1e300]),
                         st.floats(allow_nan=True, allow_infinity=True))


def check_space(op, args, numpy_fn):
    """`check` for `logspace` and `geomspace`, which call `power` (and `log10`): within 4 ULPs, with
    NaNs and infinities at the same places, as the transcendental functions in
    `test_elementwise.py` (depending on the processor, NumPy computes them with the C library, as
    Numeric does, or with its own SIMD code)."""
    try:
        expected = numpy_fn()
    except (ValueError, IndexError, TypeError):
        with pytest.raises(Rejected):
            run_lean(op, [], args)
        return
    got = run_lean(op, [], args)
    assert got.dtype == expected.dtype and got.shape == expected.shape, (got, expected)
    nan = np.isnan(expected)
    assert np.array_equal(np.isnan(got), nan), (got, expected)
    inf = np.isinf(expected)
    assert np.array_equal(got[inf], expected[inf]), (got, expected)
    fin = ~nan & ~inf
    ok = np.abs(got[fin] - expected[fin]) <= 4 * np.spacing(np.abs(expected[fin]))
    assert ok.all(), (got[fin][~ok], expected[fin][~ok])


@given(SPACE_FLOATS, SPACE_FLOATS, st.integers(0, 12), st.booleans(),
       st.sampled_from([10.0, 2.0, 0.5, 3.7, -2.0]))
def test_logspace(start, stop, num, endpoint, base):
    check_space("logspace", [scalar_arg(start), scalar_arg(stop), num, str(endpoint).lower(),
                             scalar_arg(base)],
                lambda: numpy_call(lambda: np.logspace(start, stop, num, endpoint=endpoint,
                                                       base=base)))


@given(SPACE_FLOATS, SPACE_FLOATS, st.integers(0, 12), st.booleans())
def test_geomspace(start, stop, num, endpoint):
    check_space("geomspace", [scalar_arg(start), scalar_arg(stop), num, str(endpoint).lower()],
                lambda: numpy_call(lambda: np.geomspace(start, stop, num, endpoint=endpoint)))


@given(st.integers(0, 6))
def test_identity(n):
    check("identity", [], [n], lambda: np.identity(n))
