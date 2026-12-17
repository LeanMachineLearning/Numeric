"""Differential tests of `Numeric.NDArray.Quantile`: median, quantile and percentile (the `linear`
method, scalar `q`), on arrays of every real data type, with NaNs, infinities and signed zeros."""

import struct

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check
from strategies import ALL_DTYPES, arrays, axes_for
from test_keywords import numpy_call

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=5)


def float_arg(x):
    """The command-line form of a `float64`: its bits."""
    return "f:%d" % struct.unpack("<Q", struct.pack("<d", x))[0]


@st.composite
def cases(draw):
    a = draw(SMALL_SHAPES.flatmap(lambda s: DTYPES.flatmap(lambda dt: arrays(dt, s))))
    return a, draw(axes_for(a.ndim)), draw(st.booleans())


def check_order(op, inputs, args, numpy_fn):
    """`check` for order statistics on random arrays, with zeros compared up to sign: NumPy selects
    the order statistics with `partition`, which is not stable, so when a fiber holds both `0.0` and
    `-0.0`, which of them it picks depends on its algorithm (Numeric sorts stably)."""
    check(op, inputs, args, numpy_fn, signed_zeros=False)


def axis_kw(axes):
    return None if axes is None else tuple(axes)


QS = st.one_of(st.floats(0, 1), st.sampled_from([0.0, 0.25, 0.5, 1.0, 1 / 3]),
               st.sampled_from([-0.25, 1.5, float("nan")]))


@given(cases())
def test_median(case):
    a, axes, keepdims = case
    check_order("median", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.median(a, axis=axis_kw(axes), keepdims=keepdims)))


@given(cases(), QS)
def test_quantile(case, q):
    a, axes, keepdims = case
    check_order("quantile", [a], [float_arg(q), axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.quantile(a, q, axis=axis_kw(axes), keepdims=keepdims)))


@given(cases(), st.one_of(st.floats(0, 100), st.sampled_from([0.0, 50.0, 100.0, 33.0, -1.0, 101.0])))
def test_percentile(case, q):
    a, axes, keepdims = case
    check_order("percentile", [a], [float_arg(q), axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.percentile(a, q, axis=axis_kw(axes), keepdims=keepdims)))


def test_examples():
    i8 = np.array([-100, 100], dtype=np.int8)
    check("quantile", [i8], [float_arg(0.5), "none", "false"], lambda: numpy_call(lambda: np.quantile(i8, 0.5)))
    check("median", [i8], ["none", "false"], lambda: np.median(i8))
    inf = np.array([1.0, np.inf])
    check("quantile", [inf], [float_arg(1.0), "none", "false"], lambda: numpy_call(lambda: np.quantile(inf, 1.0)))
    z = np.array([-0.0])
    check("median", [z], ["none", "false"], lambda: np.median(z))
    check("quantile", [z], [float_arg(0.5), "none", "false"], lambda: np.quantile(z, 0.5))
    e = np.zeros((3, 0))
    check("median", [e], ["1", "false"], lambda: numpy_call(lambda: np.median(e, axis=1)))
    check("quantile", [e], [float_arg(0.5), "1", "false"], lambda: np.quantile(e, 0.5, axis=1))
    f = np.array([3.0, 1.0, 2.0, 5.0], dtype=np.float32)
    check("percentile", [f], [float_arg(33.0), "none", "false"], lambda: np.percentile(f, 33.0))


# --- the nan versions ------------------------------------------------------------------------------

@st.composite
def nan_cases(draw):
    """Arrays with NaNs, along axes of any length (NumPy's nanmedian takes another path below 600
    entries)."""
    dt = draw(DTYPES)
    if np.dtype(dt).kind == "f":
        width = np.dtype(dt).itemsize * 8
        elems = st.one_of(st.floats(width=width), st.just(float("nan")))
        s = draw(st.sampled_from([draw(SMALL_SHAPES), (2, 601), (601,)]))
        a = draw(hnp.arrays(dt, s, elements=elems))
    else:
        a = draw(SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)))
    return a, draw(axes_for(a.ndim)), draw(st.booleans())


@given(nan_cases())
def test_nanmedian(case):
    a, axes, keepdims = case
    check_order("nanmedian", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.nanmedian(a, axis=axis_kw(axes), keepdims=keepdims)))


@given(nan_cases(), QS, st.sampled_from(["nanquantile", "nanpercentile"]))
def test_nanquantile(case, q, op):
    a, axes, keepdims = case
    qq = q * 100 if op == "nanpercentile" else q
    fn = getattr(np, op)
    check_order(op, [a], [float_arg(qq), axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: fn(a, qq, axis=axis_kw(axes), keepdims=keepdims)))


def test_nanmedian_examples():
    for a, ax in [(np.array([[1e308]]), "1"), (np.array([[-0.0, -0.0]]), "1"),
                  (np.array([[np.nan, np.nan]]), "1"), (np.array([1e308, 1e308, 1e308]), "none"),
                  (np.zeros((0, 3)), "1"), (np.array([[1.0, np.nan, 3.0, 5.0]]), "1")]:
        axis = None if ax == "none" else int(ax)
        check("nanmedian", [a], [ax, "false"], lambda: numpy_call(lambda: np.nanmedian(a, axis=axis)))
