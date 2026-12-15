"""Hypothesis strategies shared by the differential tests."""

import numpy as np
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

SHAPES = hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=4)
ANY_FLOAT = st.floats(allow_nan=True, allow_infinity=True, width=64)
SMALL_INT_FLOAT = st.integers(-1000, 1000).map(float)
INT64 = st.integers(-(2**63), 2**63 - 1)

ALL_DTYPES = [np.bool_, np.int8, np.int16, np.int32, np.int64,
              np.uint8, np.uint16, np.uint32, np.uint64, np.float32, np.float64]
COMPLEX_DTYPES = [np.complex64, np.complex128]
# The 13 data types of the array API standard: the real ones of ALL_DTYPES and the complex ones.
DTYPES = ALL_DTYPES + COMPLEX_DTYPES


def arrays(dtype, shape, elements=None):
    return hnp.arrays(dtype, shape, elements=elements)


def numeric_arrays(shape, exact=False):
    """float64 arrays (arbitrary floats, or integer values when `exact`) or int64 arrays."""
    return st.one_of(
        arrays(np.float64, shape, SMALL_INT_FLOAT if exact else ANY_FLOAT),
        arrays(np.int64, shape, st.integers(-1000, 1000) if exact else INT64),
    )


def shape_pairs():
    """Pairs of shapes that broadcast together, or arbitrary pairs."""
    broadcastable = hnp.mutually_broadcastable_shapes(num_shapes=2, max_dims=4, max_side=4).map(
        lambda bs: bs.input_shapes)
    return st.one_of(broadcastable, st.tuples(SHAPES, SHAPES))


@st.composite
def axes_for(draw, ndim):
    """`None`, or a list of axes, including out-of-range and repeated ones that NumPy rejects."""
    if draw(st.booleans()):
        return None
    return draw(st.lists(st.integers(-ndim - 1, ndim), max_size=ndim + 1))
