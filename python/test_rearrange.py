"""Differential tests of `Numeric.NDArray.Rearrange`: lexsort (1-dimensional keys), resize and
trim_zeros, on arrays of every real data type."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ALL_DTYPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=4)


@st.composite
def lexsort_cases(draw):
    dt = draw(DTYPES)
    n = draw(st.integers(0, 8))
    k = draw(st.integers(1, 3))
    small = st.booleans() if dt is np.bool_ else None
    keys = []
    for _ in range(k):
        m = n if draw(st.integers(0, 6)) > 0 else draw(st.integers(0, 8))
        if np.dtype(dt).kind in "iu":
            keys.append(draw(hnp.arrays(dt, (m,), elements=st.integers(0, 3))))
        else:
            keys.append(draw(arrays(dt, (m,), small)))
    return keys


@given(lexsort_cases())
def test_lexsort(keys):
    check("lexsort", keys, [], lambda: np.lexsort(tuple(keys)))


@given(SMALL_SHAPES.flatmap(lambda s: DTYPES.flatmap(lambda dt: arrays(dt, s))),
       hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=5))
def test_resize(a, s):
    check("resize", [a], [",".join(map(str, s))], lambda: np.resize(a, s))


@st.composite
def trim_cases(draw):
    dt = draw(DTYPES)
    s = draw(SMALL_SHAPES)
    if np.dtype(dt).kind == "b":
        a = draw(arrays(dt, s))
    elif np.dtype(dt).kind == "f":
        a = draw(hnp.arrays(dt, s, elements=st.sampled_from([0.0, -0.0, 1.5, float("nan")])))
    else:
        a = draw(hnp.arrays(dt, s, elements=st.integers(0, 1)))
    return a, draw(st.sampled_from(["fb", "f", "b", "BF", "x"]))


@given(trim_cases())
def test_trim_zeros(case):
    a, trim = case
    check("trim_zeros", [a], [trim], lambda: np.asarray(np.trim_zeros(a, trim)))
