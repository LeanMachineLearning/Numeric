"""Differential tests of `Numeric.NDArray.Histogram`: bincount (with and without weights) and
digitize, on arrays of every real data type."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ALL_DTYPES, arrays
from test_keywords import numpy_call

INTEGRAL = [np.bool_, np.int8, np.int16, np.int32, np.int64,
            np.uint8, np.uint16, np.uint32, np.uint64]


@st.composite
def bincount_cases(draw):
    dt = draw(st.sampled_from(INTEGRAL))
    shape = draw(st.sampled_from([(draw(st.integers(0, 8)),), (), (2, 2)]))
    lo = -3 if np.dtype(dt).kind == "i" and draw(st.integers(0, 4)) == 0 else 0
    elems = st.booleans() if dt is np.bool_ else st.integers(lo, 9)
    x = draw(hnp.arrays(dt, shape, elements=elems))
    return x, draw(st.integers(0, 12))


@given(bincount_cases())
def test_bincount(case):
    x, ml = case
    check("bincount", [x], [ml], lambda: np.bincount(x, minlength=ml))


@given(bincount_cases(), st.sampled_from(ALL_DTYPES), st.integers(0, 2))
def test_bincount_weights(case, wdt, extra):
    x, ml = case
    n = x.size if x.ndim == 1 else 1
    w = np.resize(np.arange(-3, 7, dtype=np.float64), n + (extra == 2)).astype(wdt)
    if np.dtype(wdt).kind == "f":
        w = w * np.array(0.37, dtype=wdt)
    check("bincount_weights", [x, w], [ml],
          lambda: numpy_call(lambda: np.bincount(x, weights=w, minlength=ml)))


@st.composite
def digitize_cases(draw):
    dt = draw(st.sampled_from(ALL_DTYPES))
    x = draw(arrays(dt, draw(hnp.array_shapes(min_dims=0, max_dims=2, min_side=0, max_side=4))))
    b = draw(arrays(dt, (draw(st.integers(0, 6)),)))
    kind = draw(st.integers(0, 3))
    if kind == 1:
        b = np.sort(b)
    elif kind == 2:
        b = np.sort(b)[::-1].copy()
    elif kind == 3:
        b = np.full(b.shape, b[0] if b.size else 0, dtype=dt)
    return x, b, draw(st.booleans())


@given(digitize_cases())
def test_digitize(case):
    x, b, right = case
    check("digitize", [x, b], [str(right).lower()],
          lambda: numpy_call(lambda: np.digitize(x, b, right=right)))
