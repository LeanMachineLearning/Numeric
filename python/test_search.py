"""Differential tests of `Numeric.NDArray.Search`: searchsorted, nonzero and count_nonzero."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check
from harness_multi import check_multi
from strategies import ALL_DTYPES, ANY_FLOAT, SHAPES, arrays, axes_for

FEW_FLOATS = st.sampled_from([0.0, -0.0, 1.0, -1.0, 2.5, np.inf, -np.inf, np.nan])
DTYPES = st.sampled_from(ALL_DTYPES)


@st.composite
def searchsorted_inputs(draw):
    kind = draw(st.sampled_from(["float", "few", "int", "any"]))
    dt = {"float": np.float64, "few": np.float64, "int": np.int64}.get(kind) or draw(DTYPES)
    elems = {"float": ANY_FLOAT, "few": FEW_FLOATS, "int": st.integers(-5, 5)}.get(kind)
    if draw(st.integers(0, 4)) > 0:
        # NumPy's result is specified only for a sorted 1-dimensional `x1`.
        x1 = np.sort(draw(arrays(dt, (draw(st.integers(0, 8)),), elems)))
    else:
        # Not 1-dimensional: NumPy rejects it.
        x1 = draw(arrays(dt, draw(st.sampled_from([(), (2, 2), (0, 3), (1, 1, 2)])), elems))
    x2 = draw(arrays(dt, draw(SHAPES), elems))
    return x1, x2


@given(searchsorted_inputs(), st.sampled_from(["left", "right"]))
def test_searchsorted(x1_x2, side):
    x1, x2 = x1_x2
    check("searchsorted", [x1, x2], [side], lambda: np.searchsorted(x1, x2, side=side))


@given(SHAPES.flatmap(lambda s: st.one_of(
    arrays(np.float64, s, FEW_FLOATS),
    arrays(np.int64, s, st.integers(-1, 1)),
    DTYPES.flatmap(lambda dt: arrays(dt, s)))))
def test_nonzero(a):
    check_multi("nonzero", [a], [], lambda: np.nonzero(a))


@given(SHAPES.flatmap(lambda s: st.tuples(
    st.one_of(arrays(np.float64, s, FEW_FLOATS), DTYPES.flatmap(lambda dt: arrays(dt, s))),
    axes_for(len(s)))),
    st.booleans())
def test_count_nonzero(a_axes, keepdims):
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    check("count_nonzero", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: np.asarray(np.count_nonzero(a, axis=ax, keepdims=keepdims), dtype=np.int64))
