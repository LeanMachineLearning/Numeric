"""Differential tests of the complex elementwise functions and of the binary functions with type
promotion.

NumPy computes most complex functions with the C library, whose last bits depend on the machine and
on the library's version. Results are compared bit for bit (any NaN matches any NaN) where NumPy
uses its own code (`square`, `round`, `isnan`, `isinf`, `isfinite`, `reciprocal`, `maximum`,
`minimum` and the comparisons), and otherwise within a few units in the last place
(`assert_close_complex`; for `power`, a tolerance that grows with `|w log z|`). `Numeric/Scalar/Complex.lean` documents the differences measured against
the C library of the machine where it was written (bit for bit for `sqrt`, `log1p`, and `exp`, `sin`,
`cos`, `tan`, `sinh`, `cosh`, `tanh` on `complex64`; a few ULPs for the others).

Lean has a single NaN, so the inputs only hold NaNs with a positive sign: a negative NaN loses its
sign in Numeric, which changes the sign of some results copied from it.
"""
import warnings

import numpy as np
import pytest
from hypothesis import assume, given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import Rejected, check, run_lean
from strategies import DTYPES, SHAPES, shape_pairs

COMPLEX = [np.complex64, np.complex128]


def specials(width):
    big = 3e38 if width == 32 else 1e308
    tiny = 1e-45 if width == 32 else 5e-324
    # Rounded to the width, so that each value is exactly representable (Hypothesis requires it).
    real = np.float32 if width == 32 else np.float64
    values = [0.0, -0.0, np.inf, -np.inf, np.nan, 1.0, -1.0, big, -big, tiny, -tiny,
              0.5, 2.0, 1e-3, 710.0, -745.0, 89.0, -104.0]
    return st.sampled_from([float(real(v)) for v in values])


def part(width):
    return st.one_of(st.floats(width=width, allow_nan=False), specials(width),
                     st.floats(-4, 4, width=width))


def positive_nans(x):
    return np.where(np.isnan(x), x.dtype.type(np.nan), x)


@st.composite
def complex_arrays(draw, shape=None):
    dt = np.dtype(draw(st.sampled_from(COMPLEX)))
    width = dt.itemsize * 4
    shape = draw(SHAPES) if shape is None else shape
    real = np.float32 if width == 32 else np.float64
    re = draw(hnp.arrays(real, shape, elements=part(width)))
    im = draw(hnp.arrays(real, shape, elements=part(width)))
    z = np.empty(shape, dtype=dt)
    z.real, z.imag = positive_nans(re), positive_nans(im)
    return z


def quiet(fn):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        with np.errstate(all="ignore"):
            return fn()


# Tolerance of the functions that are not compared bit for bit, in units in the last place (ULPs) of
# the expected part, or of the larger part of the expected value. The largest differences observed
# on samples of millions of arguments are 4 ULPs of the larger part.
COMPLEX_ULPS = 8


def power_ulps(z, w):
    """The tolerance of complex `power`, entry by entry: `power` is `exp (w log z)`, and an error of
    one rounding in `w log z` becomes about `|w log z|` ULPs of the result."""
    try:
        with np.errstate(all="ignore"):
            t = np.abs(np.asarray(w, np.complex128) * np.log(np.asarray(z, np.complex128)))
    except ValueError:
        # Shapes that do not broadcast: NumPy raises, and the tolerance is not used.
        return COMPLEX_ULPS
    return COMPLEX_ULPS + 4 * np.nan_to_num(t, nan=0.0, posinf=0.0)


def ordered(x):
    """The bits of the floats `x` as integers in the order of the floats, `-0.0` and `0.0` both
    sent to `0`: the ULP distance of two floats is the difference of their images."""
    bits = {4: np.int32, 8: np.int64}[x.dtype.itemsize]
    i = x.view(bits).astype(np.int64)
    return np.where(i < 0, np.int64(np.iinfo(bits).min) - i, i)


def assert_close_complex(got, expected, ulps=COMPLEX_ULPS):
    """Same dtype and shape; in each part, NaNs and infinities at the same places (infinities with
    the same sign); the other entries within `ulps` ULPs of the expected part, or within `ulps` ULPs
    of the larger part (in absolute value) of the expected value."""
    expected = np.asarray(expected)
    assert got.dtype == expected.dtype, (got.dtype, expected.dtype)
    assert got.shape == expected.shape, (got.shape, expected.shape)
    if got.dtype.kind != "c":
        assert np.array_equal(got, expected), (got, expected)
        return
    with np.errstate(all="ignore"):
        scale = np.maximum(np.abs(expected.real), np.abs(expected.imag))
        spacing = np.spacing(scale).astype(np.float64)
    for g, e in ((got.real, expected.real), (got.imag, expected.imag)):
        nan = np.isnan(e)
        assert np.array_equal(np.isnan(g), nan), (got, expected)
        inf = np.isinf(e)
        assert np.array_equal(g[inf], e[inf]), (got, expected)
        assert not np.isinf(g[~inf]).any(), (got, expected)
        fin = ~nan & ~inf
        ok = np.abs(ordered(g) - ordered(e)) <= ulps
        with np.errstate(all="ignore"):
            ok |= np.abs(g.astype(np.float64) - e.astype(np.float64)) <= ulps * spacing
        assert ok[fin].all(), (g[fin][~ok[fin]], e[fin][~ok[fin]])


def assert_close_real(got, expected, ulps, scale):
    """Same dtype and shape; NaNs and infinities at the same places; the other entries within `ulps`
    ULPs of the expected entry or of the entry of `scale`."""
    expected = np.asarray(expected)
    assert got.dtype == expected.dtype, (got.dtype, expected.dtype)
    assert got.shape == expected.shape, (got.shape, expected.shape)
    nan = np.isnan(expected)
    assert np.array_equal(np.isnan(got), nan), (got, expected)
    inf = np.isinf(expected)
    assert np.array_equal(got[inf], expected[inf]), (got, expected)
    fin = ~nan & ~inf
    ok = np.abs(ordered(got) - ordered(expected)) <= ulps
    with np.errstate(all="ignore"):
        s = np.broadcast_to(np.abs(scale), expected.shape)
        ok |= (np.abs(got.astype(np.float64) - expected.astype(np.float64))
               <= ulps * np.spacing(s).astype(np.float64))
    assert ok[fin].all(), (got[fin][~ok[fin]], expected[fin][~ok[fin]])


def check_close(op, inputs, args, numpy_fn, ulps=COMPLEX_ULPS):
    """`harness.check`, comparing complex results with `assert_close_complex`, and real results of
    transcendental functions with `assert_close_real`."""
    try:
        expected = numpy_fn()
    except (ValueError, IndexError, TypeError):
        with pytest.raises(Rejected):
            run_lean(op, inputs, args)
        return
    got = run_lean(op, inputs, args)
    expected = np.asarray(expected)
    if expected.dtype.kind == "f":
        assert_close_real(got, expected, ulps, expected)
    else:
        assert_close_complex(got, expected, ulps)


# Bit for bit: NumPy computes them with its own code, the same on every machine.
COMPLEX_UNARY_EXACT = {
    "square": np.square, "round": np.round, "isnan": np.isnan,
    "isinf": np.isinf, "isfinite": np.isfinite, "reciprocal": np.reciprocal,
}

# Within `COMPLEX_ULPS`: NumPy computes them with the C library (or its real functions), whose last
# bits depend on the machine and the library's version.
COMPLEX_UNARY_CLOSE = {
    "sign": np.sign, "sqrt": np.sqrt, "log1p": np.log1p, "exp": np.exp, "sin": np.sin, "cos": np.cos,
    "tan": np.tan, "sinh": np.sinh, "cosh": np.cosh, "tanh": np.tanh,
    "expm1": np.expm1, "log": np.log, "log2": np.log2, "log10": np.log10, "arcsin": np.arcsin,
    "arccos": np.arccos, "arctan": np.arctan, "arcsinh": np.arcsinh, "arccosh": np.arccosh,
    "arctanh": np.arctanh,
}


@pytest.mark.parametrize("op", sorted(COMPLEX_UNARY_EXACT))
@given(complex_arrays())
def test_complex_unary_exact(op, z):
    check(op, [z], [], lambda: quiet(lambda: COMPLEX_UNARY_EXACT[op](z)))


@pytest.mark.parametrize("op", sorted(COMPLEX_UNARY_CLOSE))
@given(complex_arrays())
def test_complex_unary_close(op, z):
    check_close(op, [z], [], lambda: quiet(lambda: COMPLEX_UNARY_CLOSE[op](z)))


def no_overflow(x):
    """Whether the parts of `x` are below a thousandth of the largest float of their precision."""
    x = np.asarray(x)
    if x.dtype.kind not in "fc":
        return True
    bound = np.finfo(x.dtype).max / 1e3
    return bool((np.abs(np.real(x)) < bound).all() and (np.abs(np.imag(x)) < bound).all())


COMPLEX_BINARY = {"power": np.power, "maximum": np.maximum, "minimum": np.minimum,
                  "equal": np.equal, "not_equal": np.not_equal, "less": np.less,
                  "less_equal": np.less_equal, "greater": np.greater,
                  "greater_equal": np.greater_equal}


@st.composite
def complex_pairs(draw):
    s, t = draw(shape_pairs())
    z = draw(complex_arrays(s))
    w = draw(complex_arrays(t)).astype(z.dtype)
    return z, w


@pytest.mark.parametrize("op", sorted(COMPLEX_BINARY))
@given(complex_pairs())
def test_complex_binary(op, zw):
    z, w = zw
    if op == "power":
        # NaNs that the processor creates inside `cpow` carry a sign that Lean's floats do not have
        # (see `Complex.pow`): test `power` on finite parts.
        # Parts below a thousandth of the largest float also keep `w * log z` from overflowing into
        # such NaNs (`|log z|` stays below 710).
        assume(no_overflow(z) and no_overflow(w))
        # `power` is `exp (w log z)`, whose error grows with `|w log z|` (`power_ulps`).
        check_close(op, [z, w], [], lambda: quiet(lambda: COMPLEX_BINARY[op](z, w)),
                    power_ulps(z, w))
        return
    check(op, [z, w], [], lambda: quiet(lambda: COMPLEX_BINARY[op](z, w)))


# --- Binary functions with type promotion ---------------------------------------------------------

PROMOTING = {
    "floor_divide": np.floor_divide, "remainder": np.remainder, "power": np.power,
    "maximum": np.maximum, "minimum": np.minimum, "arctan2": np.arctan2, "hypot": np.hypot,
    "copysign": np.copysign, "nextafter": np.nextafter, "logaddexp": np.logaddexp,
    "equal": np.equal, "not_equal": np.not_equal, "less": np.less, "less_equal": np.less_equal,
    "greater": np.greater, "greater_equal": np.greater_equal, "bitwise_and": np.bitwise_and,
    "bitwise_or": np.bitwise_or, "bitwise_xor": np.bitwise_xor, "left_shift": np.left_shift,
    "right_shift": np.right_shift, "logical_and": np.logical_and, "logical_or": np.logical_or,
    "logical_xor": np.logical_xor,
}


def small_values(dt):
    """Values that keep NumPy's and Numeric's integer powers and shifts within the cases both define
    in the same way: small magnitudes, non-negative exponents for integer powers."""
    dt = np.dtype(dt)
    if dt.kind == "b":
        return st.booleans()
    if dt.kind == "u":
        return st.integers(0, 6)
    if dt.kind == "i":
        return st.integers(-6, 6)
    if dt.kind == "f":
        return st.one_of(st.integers(-6, 6).map(float), st.floats(-4, 4, width=dt.itemsize * 8),
                         st.sampled_from([0.0, -0.0, np.inf, -np.inf, np.nan]))
    return st.builds(complex, st.integers(-3, 3).map(float), st.integers(-3, 3).map(float))


@st.composite
def promote_pairs(draw):
    s, t = draw(shape_pairs())
    da, db = draw(st.sampled_from(DTYPES)), draw(st.sampled_from(DTYPES))
    a = draw(hnp.arrays(da, s, elements=small_values(da)))
    b = draw(hnp.arrays(db, t, elements=small_values(db)))
    return positive_nans_any(a), positive_nans_any(b)


def positive_nans_any(x):
    if x.dtype.kind == "f":
        return positive_nans(x)
    if x.dtype.kind == "c":
        z = x.copy()
        z.real, z.imag = positive_nans(x.real), positive_nans(x.imag)
        return z
    return x


@pytest.mark.parametrize("op", sorted(PROMOTING))
@given(promote_pairs())
def test_promote(op, ab):
    a, b = ab
    fn = PROMOTING[op]
    try:
        expected = quiet(lambda: fn(a, b))
    except Exception:
        expected = None
    # NumPy computes the float functions of booleans and 8-bit integers in float16, which Numeric
    # does not have: it rejects them.
    assume(expected is None or np.asarray(expected).dtype != np.float16)
    if op == "power" and a.dtype.kind in "iub" and b.dtype.kind in "iu" and (b < 0).any():
        assume(False)
    if op == "power" and "c" in (a.dtype.kind, b.dtype.kind):
        # As in `test_complex_binary`: complex powers on finite parts (see `Complex.pow`), compared
        # within `COMPLEX_ULPS`.
        assume(no_overflow(a) and no_overflow(b))
        check_close(f"{op}_promote", [a, b], [], lambda: quiet(lambda: fn(a, b)),
                    power_ulps(a, b))
        return
    if op in ("arctan2", "hypot", "power") and expected is not None and \
            np.asarray(expected).dtype.kind == "f":
        # Transcendental: compared within a few ULPs, as in `test_elementwise.py`.
        ulps = 8 if np.asarray(expected).dtype == np.float32 else 4
        check_close(f"{op}_promote", [a, b], [], lambda: quiet(lambda: fn(a, b)), ulps)
        return
    if op == "logaddexp" and expected is not None:
        # `logaddexp` uses `log1p`, which Numeric computes in Lean: as in `test_elementwise.py`,
        # compared within a few ULPs of the larger argument.
        got = run_lean(f"{op}_promote", [a, b])
        ulps = 8 if expected.dtype == np.float32 else 4
        scale = quiet(lambda: np.maximum(np.abs(a), np.abs(b)).astype(expected.dtype))
        assert_close_real(got, expected, ulps, scale)
        return
    check(f"{op}_promote", [a, b], [], lambda: quiet(lambda: fn(a, b)))
