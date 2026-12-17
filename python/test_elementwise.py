"""Differential tests of the elementwise functions against NumPy.

Functions whose result is exactly defined (comparisons, rounding, `abs`, `sqrt`, `copysign`,
`nextafter`, `floor_divide`, `remainder`, integer and bitwise operations, …) are compared bit for
bit, and so is `hypot`, which Numeric computes as the C library does. The other transcendental
functions are compared within a few units in the last place (ULPs), with NaNs and infinities at the
same places: NumPy computes some of them with its own SIMD code (float32 `sin`, `exp`, `log`,
float64 `tanh`, …) rather than the C library, and Numeric computes `expm1` and `log1p` in Lean, so
the last bits can differ. `logaddexp` adds `log1p` of a small number to one of its arguments; when
the result is much smaller than the arguments, this cancellation turns a difference in the last bit
of `log1p` into a difference of many ULPs of the result, so it is compared within a few ULPs of its
larger argument.
"""
import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import Rejected, run_lean
from harness import check as check_exact
from strategies import SHAPES, arrays, shape_pairs

FLOAT_DTYPES = [np.float32, np.float64]
INT_DTYPES = [np.int8, np.int16, np.int32, np.int64, np.uint8, np.uint16, np.uint32, np.uint64]
REAL_DTYPES = INT_DTYPES + FLOAT_DTYPES
ALL_DTYPES = [np.bool_] + REAL_DTYPES

# Tolerance of the transcendental functions, in units in the last place. NumPy documents its
# float32 SIMD functions within about 4 ULPs of the correctly rounded result, hence a larger bound.
ULPS = {np.dtype(np.float32): 8, np.dtype(np.float64): 4}


def check(op, inputs, args, numpy_fn):
    """`harness.check`, with NumPy's floating-point warnings silenced."""
    with np.errstate(all="ignore"):
        check_exact(op, inputs, args, numpy_fn)


def ordered(x):
    """The bits of the floats `x` as integers in the order of the floats, `-0.0` and `0.0` both
    sent to `0`: the ULP distance of two floats is the difference of their images."""
    bits = {4: np.int32, 8: np.int64}[x.dtype.itemsize]
    i = x.view(bits).astype(np.int64)
    return np.where(i < 0, np.int64(np.iinfo(bits).min) - i, i)


def assert_close(got, expected, scale=None):
    """Same dtype and shape; NaNs and infinities at the same places; the other entries within a few
    units in the last place (`ULPS`) of the expected entry, or of the entry of `scale` if given."""
    expected = np.asarray(expected)
    assert got.dtype == expected.dtype, (got.dtype, expected.dtype)
    assert got.shape == expected.shape, (got.shape, expected.shape)
    if got.dtype.kind != "f":
        assert np.array_equal(got, expected), (got, expected)
        return
    nan = np.isnan(expected)
    assert np.array_equal(np.isnan(got), nan), (got, expected)
    inf = np.isinf(expected)
    assert np.array_equal(got[inf], expected[inf]), (got, expected)
    assert not np.isinf(got[~inf]).any(), (got, expected)
    fin = ~nan & ~inf
    ulps = ULPS[got.dtype]
    ok = np.abs(ordered(got[fin]) - ordered(expected[fin])) <= ulps
    if scale is not None:
        s = np.abs(np.broadcast_to(scale, expected.shape)[fin]).astype(got.dtype)
        diff = np.abs(got[fin].astype(np.float64) - expected[fin].astype(np.float64))
        with np.errstate(all="ignore"):  # the spacing of the largest float overflows
            ok |= diff <= ulps * np.spacing(s).astype(np.float64)
    assert ok.all(), (got[fin][~ok], expected[fin][~ok])


def check_close(op, inputs, args, numpy_fn, scale_fn=None):
    """`harness.check`, comparing with `assert_close`, with `scale_fn()` as the scale."""
    with np.errstate(all="ignore"):
        try:
            expected = numpy_fn()
        except (ValueError, TypeError):
            with pytest.raises(Rejected):
                run_lean(op, inputs, args)
            return
        scale = None if scale_fn is None else scale_fn()
    assert_close(run_lean(op, inputs, args), expected, scale)


@st.composite
def same_dtype(draw, dtypes, num_shapes, elements=None):
    """Arrays of one data type of `dtypes`, with shapes that broadcast together, or arbitrary shapes
    (which NumPy may reject)."""
    dtype = draw(st.sampled_from(dtypes))
    if num_shapes == 1:
        shapes = (draw(SHAPES),)
    elif num_shapes == 2:
        shapes = draw(shape_pairs())
    else:
        shapes = draw(st.one_of(
            hnp.mutually_broadcastable_shapes(num_shapes=num_shapes, max_dims=4, max_side=4).map(
                lambda bs: bs.input_shapes),
            st.tuples(*[SHAPES] * num_shapes)))
    elems = None if elements is None else elements(dtype)
    return tuple(draw(arrays(dtype, s, elems)) for s in shapes)


# --- Unary functions -----------------------------------------------------------------------------

REAL_UNARY = {
    "abs": np.abs, "positive": np.positive, "square": np.square, "sign": np.sign,
    "floor": np.floor, "ceil": np.ceil, "trunc": np.trunc, "round": np.round,
    "isnan": np.isnan, "isinf": np.isinf, "isfinite": np.isfinite,
}

FLOAT_UNARY_EXACT = {"reciprocal": np.reciprocal, "signbit": np.signbit, "sqrt": np.sqrt}

FLOAT_UNARY_CLOSE = {
    "exp": np.exp, "expm1": np.expm1, "log": np.log, "log1p": np.log1p, "log2": np.log2,
    "log10": np.log10, "sin": np.sin, "cos": np.cos, "tan": np.tan, "arcsin": np.arcsin,
    "arccos": np.arccos, "arctan": np.arctan, "sinh": np.sinh, "cosh": np.cosh, "tanh": np.tanh,
    "arcsinh": np.arcsinh, "arccosh": np.arccosh, "arctanh": np.arctanh,
}


@pytest.mark.parametrize("op", sorted(REAL_UNARY))
@given(same_dtype(REAL_DTYPES, 1))
def test_real_unary(op, xs):
    (a,) = xs
    check(op, [a], [], lambda: REAL_UNARY[op](a))


def positive_nans(a):
    """`a` with its NaNs replaced by the NaN with the sign bit clear. Lean has a single NaN, so
    Numeric reads every NaN as this one; `signbit` and `copysign` see the difference."""
    return np.where(np.isnan(a), a.dtype.type(np.nan), a)


@pytest.mark.parametrize("op", sorted(FLOAT_UNARY_EXACT))
@given(same_dtype(FLOAT_DTYPES, 1))
def test_float_unary_exact(op, xs):
    a = positive_nans(xs[0])
    check(op, [a], [], lambda: FLOAT_UNARY_EXACT[op](a))


@pytest.mark.parametrize("op", sorted(FLOAT_UNARY_CLOSE))
@given(same_dtype(FLOAT_DTYPES, 1))
def test_float_unary_close(op, xs):
    (a,) = xs
    check_close(op, [a], [], lambda: FLOAT_UNARY_CLOSE[op](a))


@pytest.mark.parametrize("op", sorted(FLOAT_UNARY_CLOSE))
@given(st.sampled_from(FLOAT_DTYPES).flatmap(
    lambda dt: arrays(dt, SHAPES, st.floats(-3, 3, width=np.dtype(dt).itemsize * 8))))
def test_float_unary_close_small(op, a):
    # Arguments of moderate size, where all these functions have interesting values.
    check_close(op, [a], [], lambda: FLOAT_UNARY_CLOSE[op](a))


@given(same_dtype(INT_DTYPES + [np.bool_], 1))
def test_invert(xs):
    (a,) = xs
    check("invert", [a], [], lambda: np.invert(a))


@given(arrays(np.bool_, SHAPES))
def test_logical_not(a):
    check("logical_not", [a], [], lambda: np.logical_not(a))


def test_round_half_to_even():
    for dt in FLOAT_DTYPES:
        a = np.array([0.5, 1.5, 2.5, -0.5, -1.5, -2.5, 0.49999997, 2.0**52 + 1, -0.0], dtype=dt)
        check("round", [a], [], lambda: np.round(a))


# --- Binary functions ----------------------------------------------------------------------------

REAL_BINARY = {
    "floor_divide": np.floor_divide, "remainder": np.remainder, "maximum": np.maximum,
    "minimum": np.minimum, "power": np.power,
}

FLOAT_BINARY_EXACT = {"divide": np.divide, "copysign": np.copysign, "nextafter": np.nextafter}

FLOAT_BINARY_CLOSE = {"arctan2": np.arctan2, "hypot": np.hypot, "logaddexp": np.logaddexp}

COMPARISONS = {
    "equal": np.equal, "not_equal": np.not_equal, "less": np.less, "less_equal": np.less_equal,
    "greater": np.greater, "greater_equal": np.greater_equal,
}

BITWISE = {"bitwise_and": np.bitwise_and, "bitwise_or": np.bitwise_or,
           "bitwise_xor": np.bitwise_xor}

SHIFTS = {"left_shift": np.left_shift, "right_shift": np.right_shift}

LOGICAL = {"logical_and": np.logical_and, "logical_or": np.logical_or,
           "logical_xor": np.logical_xor}


@pytest.mark.parametrize("op", sorted(REAL_BINARY))
@given(same_dtype(REAL_DTYPES, 2))
def test_real_binary(op, xs):
    a, b = xs
    if op == "power" and a.dtype.kind == "f":
        check_close(op, [a, b], [], lambda: np.power(a, b))
    else:
        check(op, [a, b], [], lambda: REAL_BINARY[op](a, b))


@given(same_dtype(INT_DTYPES, 2, lambda dt: st.integers(-3, 3) if np.dtype(dt).kind == "i"
                  else st.integers(0, 3)))
def test_power_small_integers(xs):
    # Exponents in a small range, negative ones included, which NumPy rejects.
    a, b = xs
    check("power", [a, b], [], lambda: np.power(a, b))


@pytest.mark.parametrize("op", sorted(FLOAT_BINARY_EXACT))
@given(same_dtype(FLOAT_DTYPES, 2))
def test_float_binary_exact(op, xs):
    a, b = map(positive_nans, xs)
    check(op, [a, b], [], lambda: FLOAT_BINARY_EXACT[op](a, b))


@pytest.mark.parametrize("op", sorted(FLOAT_BINARY_CLOSE))
@given(same_dtype(FLOAT_DTYPES, 2))
def test_float_binary_close(op, xs):
    a, b = xs
    scale = (lambda: np.maximum(np.abs(a), np.abs(b))) if op == "logaddexp" else None
    check_close(op, [a, b], [], lambda: FLOAT_BINARY_CLOSE[op](a, b), scale)


@given(st.sampled_from(FLOAT_DTYPES).flatmap(lambda dt: st.tuples(*[arrays(
    dt, (50,), st.floats(-30, 30, width=np.dtype(dt).itemsize * 8))] * 2)))
def test_logaddexp_moderate(ab):
    # Arguments where `exp` neither overflows nor underflows, cancellations included.
    a, b = ab
    check_close("logaddexp", [a, b], [], lambda: np.logaddexp(a, b),
                lambda: np.maximum(np.abs(a), np.abs(b)))


@pytest.mark.parametrize("op", ["floor_divide", "remainder"])
@given(same_dtype(FLOAT_DTYPES, 2, lambda dt: st.integers(-20, 20).map(float)))
def test_floor_divide_remainder_small(op, xs):
    # Small integer values, where the quotients and remainders are interesting, zeros included.
    a, b = xs
    check(op, [a, b], [], lambda: REAL_BINARY[op](a, b))


@pytest.mark.parametrize("op", ["floor_divide", "remainder"])
@given(same_dtype(INT_DTYPES, 2, lambda dt: st.integers(-5, 5) if np.dtype(dt).kind == "i"
                  else st.integers(0, 5)))
def test_floor_divide_remainder_small_integers(op, xs):
    a, b = xs
    check(op, [a, b], [], lambda: REAL_BINARY[op](a, b))


@pytest.mark.parametrize("op", sorted(COMPARISONS))
@given(same_dtype(ALL_DTYPES, 2))
def test_comparisons(op, xs):
    a, b = xs
    check(op, [a, b], [], lambda: COMPARISONS[op](a, b))


@pytest.mark.parametrize("op", sorted(BITWISE))
@given(same_dtype(INT_DTYPES + [np.bool_], 2))
def test_bitwise(op, xs):
    a, b = xs
    check(op, [a, b], [], lambda: BITWISE[op](a, b))


@pytest.mark.parametrize("op", sorted(SHIFTS))
@given(same_dtype(INT_DTYPES, 2))
def test_shifts(op, xs):
    a, b = xs
    check(op, [a, b], [], lambda: SHIFTS[op](a, b))


@st.composite
def shift_inputs(draw):
    s, t = draw(shape_pairs())
    dtype = draw(st.sampled_from(INT_DTYPES))
    low = -5 if np.dtype(dtype).kind == "i" else 0
    return draw(arrays(dtype, s)), draw(arrays(dtype, t, st.integers(low, 70)))


@pytest.mark.parametrize("op", sorted(SHIFTS))
@given(shift_inputs())
def test_shifts_small(op, xs):
    # Shifts around the number of bits, negative ones included.
    a, b = xs
    check(op, [a, b], [], lambda: SHIFTS[op](a, b))


@pytest.mark.parametrize("op", sorted(LOGICAL))
@given(same_dtype([np.bool_], 2))
def test_logical(op, xs):
    a, b = xs
    check(op, [a, b], [], lambda: LOGICAL[op](a, b))


def test_mixed_dtypes_rejected():
    # Type promotion is not supported yet: mixed data types are rejected.
    with pytest.raises(Rejected):
        run_lean("maximum", [np.zeros(2), np.zeros(2, np.int64)])


# --- where and clip ------------------------------------------------------------------------------

@st.composite
def where_inputs(draw):
    s, t, u = draw(st.one_of(
        hnp.mutually_broadcastable_shapes(num_shapes=3, max_dims=4, max_side=4).map(
            lambda bs: bs.input_shapes),
        st.tuples(SHAPES, SHAPES, SHAPES)))
    dtype = draw(st.sampled_from(ALL_DTYPES))
    return draw(arrays(np.bool_, s)), draw(arrays(dtype, t)), draw(arrays(dtype, u))


@given(where_inputs())
def test_where(cxy):
    c, x, y = cxy
    check("where", [c, x, y], [], lambda: np.where(c, x, y))


@given(same_dtype(REAL_DTYPES, 3))
def test_clip(xs):
    # NumPy's clip with array bounds returns the bound on ties, the array API keeps `x`: they only
    # differ on signed zeros, which are replaced by `0.0` here (see `test_clip_scalar_bounds`).
    x, lo, hi = (np.where(v == 0, np.zeros_like(v), v) for v in xs)
    check("clip", [x, lo, hi], [], lambda: np.clip(x, lo, hi))


@given(st.sampled_from(REAL_DTYPES).flatmap(lambda dt: st.tuples(
    arrays(dt, SHAPES), arrays(dt, ()), arrays(dt, ()))))
def test_clip_scalar_bounds(xs):
    # With 0-dimensional bounds, NumPy keeps `x` on ties, as the array API specifies.
    x, lo, hi = xs
    check("clip", [x, lo, hi], [], lambda: np.clip(x, lo, hi))


@given(st.data())
def test_hypot_exact(data):
    """`hypot`: compared bit for bit."""
    dt = data.draw(st.sampled_from(FLOAT_DTYPES))
    s, t = data.draw(shape_pairs())
    x = positive_nans(data.draw(arrays(dt, s)))
    y = positive_nans(data.draw(arrays(dt, t)))
    check("hypot", [x, y], [], lambda: np.hypot(x, y))
