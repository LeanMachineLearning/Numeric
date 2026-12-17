"""Differential tests of `Numeric.NDArray.Diagonal`: diagonal, trace (with `dtype`), diag, outer and
argwhere, on arrays of every data type.

The values of `trace` on floats are small integers, so that every partial sum is exact: NumPy sums
the diagonals pairwise, as Numeric does, only when no other axis comes after the two axes in memory;
otherwise its iterator adds them one by one. `test_pairwise.py` tests the traces of matrices on
arbitrary values."""

import numpy as np
from hypothesis import assume, given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ALL_DTYPES, COMPLEX_DTYPES, arrays
from test_keywords import cast_in_range, dtype_arg, exact_arrays, numpy_call, target_dtypes

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=4)
ANY = SMALL_SHAPES.flatmap(lambda s: DTYPES.flatmap(lambda dt: arrays(dt, s)))


@given(ANY, st.integers(-5, 5), st.integers(-5, 4), st.integers(-5, 4))
def test_diagonal(a, offset, a1, a2):
    check("diagonal", [a], [offset, a1, a2],
          lambda: np.diagonal(a, offset=offset, axis1=a1, axis2=a2))


@st.composite
def trace_cases(draw):
    src = draw(st.sampled_from(ALL_DTYPES + COMPLEX_DTYPES))
    a = draw(SMALL_SHAPES.flatmap(lambda s: exact_arrays(src, s)))
    return a, draw(target_dtypes(src))


@given(trace_cases(), st.integers(-5, 5), st.integers(-5, 4), st.integers(-5, 4))
def test_trace(case, offset, a1, a2):
    a, dt = case
    assume(cast_in_range(a, dt))
    check("trace", [a], [offset, a1, a2, dtype_arg(dt)],
          lambda: numpy_call(lambda: np.trace(a, offset=offset, axis1=a1, axis2=a2, dtype=dt)))


@given(ANY, st.integers(-5, 5))
def test_diag(a, k):
    check("diag", [a], [k], lambda: np.diag(a, k))


@given(DTYPES.flatmap(lambda dt: st.tuples(SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)),
                                           SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)))))
def test_outer(ab):
    a, b = ab
    check("outer", [a, b], [], lambda: numpy_call(lambda: np.outer(a, b)))


@given(ANY)
def test_argwhere(a):
    check("argwhere", [a], [], lambda: np.argwhere(a))


def test_examples():
    m = np.arange(12, dtype=np.int64).reshape(3, 4)
    for k in range(-4, 5):
        check("diagonal", [m], [k, 0, 1], lambda: np.diagonal(m, offset=k))
        check("diagonal", [m], [k, 1, 0], lambda: np.diagonal(m, offset=k, axis1=1, axis2=0))
        check("diag", [m], [k], lambda: np.diag(m, k))
    t = np.arange(24, dtype=np.float64).reshape(2, 3, 4)
    check("diagonal", [t], [1, 2, 0], lambda: np.diagonal(t, 1, 2, 0))
    check("trace", [t], [0, -1, 0, "none"], lambda: np.trace(t, 0, -1, 0))
    v = np.array([1, 2, 3], dtype=np.int8)
    check("diag", [v], [-2], lambda: np.diag(v, -2))
    check("argwhere", [np.array(True)], [], lambda: np.argwhere(np.array(True)))
    check("argwhere", [np.array(0.0)], [], lambda: np.argwhere(np.array(0.0)))
