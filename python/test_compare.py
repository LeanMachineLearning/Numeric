"""Differential tests of `Numeric.NDArray.Compare`: isclose, allclose, array_equal and array_equiv,
on two arrays of the same real data type, with NaNs, infinities and broadcasting."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ALL_DTYPES, arrays
from test_keywords import numpy_call
from test_quantile import float_arg

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3)


@st.composite
def pairs(draw):
    """Two arrays of one data type: often equal or close, with broadcastable or random shapes."""
    dt = draw(DTYPES)
    s = draw(SMALL_SHAPES)
    a = draw(arrays(dt, s))
    kind = draw(st.integers(0, 3))
    if kind == 0:
        b = a.copy()
    elif kind == 1 and np.dtype(dt).kind == "f":
        b = numpy_call(lambda: (a * np.array(1 + 1e-6, dtype=dt)).astype(dt))
    else:
        t = s if draw(st.booleans()) else draw(SMALL_SHAPES)
        b = draw(arrays(dt, t))
    return a, b


TOLS = st.sampled_from([(1e-5, 1e-8), (0.0, 0.0), (1e-3, 1e-3), (0.5, 0.0)])


@given(pairs(), TOLS, st.booleans())
def test_isclose(ab, tols, equal_nan):
    a, b = ab
    rtol, atol = tols
    args = [float_arg(rtol), float_arg(atol), str(equal_nan).lower()]
    check("isclose", [a, b], args,
          lambda: numpy_call(lambda: np.isclose(a, b, rtol=rtol, atol=atol, equal_nan=equal_nan)))
    check("allclose", [a, b], args,
          lambda: numpy_call(lambda: np.allclose(a, b, rtol=rtol, atol=atol, equal_nan=equal_nan)))


@given(pairs(), st.booleans())
def test_array_equal(ab, equal_nan):
    a, b = ab
    check("array_equal", [a, b], [str(equal_nan).lower()],
          lambda: np.array_equal(a, b, equal_nan=equal_nan))
    check("array_equiv", [a, b], [], lambda: np.array_equiv(a, b))
