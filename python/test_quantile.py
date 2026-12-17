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


def axis_kw(axes):
    return None if axes is None else tuple(axes)


QS = st.one_of(st.floats(0, 1), st.sampled_from([0.0, 0.25, 0.5, 1.0, 1 / 3]),
               st.sampled_from([-0.25, 1.5, float("nan")]))


@given(cases())
def test_median(case):
    a, axes, keepdims = case
    check("median", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.median(a, axis=axis_kw(axes), keepdims=keepdims)))


@given(cases(), QS)
def test_quantile(case, q):
    a, axes, keepdims = case
    check("quantile", [a], [float_arg(q), axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.quantile(a, q, axis=axis_kw(axes), keepdims=keepdims)))


@given(cases(), st.one_of(st.floats(0, 100), st.sampled_from([0.0, 50.0, 100.0, 33.0, -1.0, 101.0])))
def test_percentile(case, q):
    a, axes, keepdims = case
    check("percentile", [a], [float_arg(q), axes_arg(axes), str(keepdims).lower()],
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
