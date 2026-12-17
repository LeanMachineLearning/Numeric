"""Differential tests of `Numeric.NDArray.Assign`: put (modes raise, wrap, clip), place and ix_, on
arrays of every real data type."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import Rejected, check
from harness_multi import check_multi
from strategies import ALL_DTYPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3)


def put_np(a, ind, v, mode):
    a = a.copy()
    np.put(a, np.array(ind, dtype=np.intp), v, mode=mode)
    return a


@st.composite
def put_cases(draw):
    dt = draw(DTYPES)
    a = draw(SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)))
    ind = draw(st.lists(st.integers(-8, 8), max_size=5))
    v = draw(arrays(dt, (draw(st.integers(0, 3)),)))
    return a, ind, v, draw(st.sampled_from(["raise", "wrap", "clip"]))


@given(put_cases())
def test_put(case):
    a, ind, v, mode = case
    check("put", [a, v], [",".join(map(str, ind)), mode], lambda: put_np(a, ind, v, mode))


def place_np(a, m, v):
    a = a.copy()
    np.place(a, m, v)
    return a


@st.composite
def place_cases(draw):
    dt = draw(DTYPES)
    a = draw(SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)))
    shape = a.shape if draw(st.integers(0, 5)) > 0 else draw(SMALL_SHAPES)
    m = draw(arrays(np.bool_, shape))
    v = draw(arrays(dt, (draw(st.integers(0, 3)),)))
    return a, m, v


@given(place_cases())
def test_place(case):
    a, m, v = case
    check("place", [a, m, v], [], lambda: place_np(a, m, v))


@st.composite
def ix_cases(draw):
    n = draw(st.integers(0, 3))
    out = []
    for _ in range(n):
        dt = draw(st.sampled_from([np.int8, np.int64, np.uint16, np.bool_, np.float64]))
        shape = draw(st.sampled_from([(draw(st.integers(0, 4)),), (), (1, 2)]))
        if np.dtype(dt).kind == "f" and draw(st.booleans()):
            shape = (0,)
        out.append(draw(arrays(dt, shape)))
    return out


@given(ix_cases())
def test_ix(arrs):
    check_multi("ix_", arrs, [], lambda: np.ix_(*arrs))
