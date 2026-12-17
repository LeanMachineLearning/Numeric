"""Differential tests of `Numeric.NDArray.Products`: dot, inner, vdot and kron, on two arrays of the
same numeric data type, real or complex (`vdot` conjugates its first argument).

Float entries, and the parts of complex entries, are small integers, so that every sum of products
is exact and NumPy's BLAS gives the same result as Numeric's sums in order."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from test_keywords import exact_arrays, numpy_call

NUMERIC = [np.int8, np.int16, np.int32, np.int64, np.uint8, np.uint16, np.uint32, np.uint64,
           np.float32, np.float64, np.complex64, np.complex128]
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3)


@st.composite
def pairs(draw):
    dt = draw(st.sampled_from(NUMERIC))
    s = draw(SMALL_SHAPES)
    t = list(draw(SMALL_SHAPES))
    if s and t and draw(st.integers(0, 3)) > 0:
        # Make the summed axes fit, for one of dot and inner.
        if draw(st.booleans()):
            t[-1] = s[-1]
        elif len(t) >= 2:
            t[-2] = s[-1]
        else:
            t[0] = s[-1]
    return draw(exact_arrays(dt, s)), draw(exact_arrays(dt, tuple(t)))


@given(pairs(), st.sampled_from(["dot", "inner", "vdot", "kron"]))
def test_products(ab, op):
    a, b = ab
    fn = getattr(np, op)
    check(op, [a, b], [], lambda: numpy_call(lambda: fn(a, b)), signed_zeros=False)
