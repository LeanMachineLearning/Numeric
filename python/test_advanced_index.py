"""Differential tests of `Numeric.NDArray.AdvancedIndex`: take, take_along_axis, integer-array
indexing along one axis and boolean-mask indexing."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ALL_DTYPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3)


def any_arrays(shape):
    return DTYPES.flatmap(lambda dt: arrays(dt, shape))


def indices(shape, n):
    """int64 indices along an axis of length `n`, mostly in range, negative ones included."""
    return arrays(np.int64, shape, st.integers(-n - 1, n))


def axis_arg(axis):
    return "none" if axis is None else str(axis)


@st.composite
def take_inputs(draw):
    a = draw(SMALL_SHAPES.flatmap(any_arrays))
    axis = draw(st.one_of(st.none(), st.integers(-a.ndim - 1, a.ndim)))
    if axis is None:
        n = a.size
    elif a.ndim == 0:
        n = 1
    elif -a.ndim <= axis < a.ndim:
        n = a.shape[axis]
    else:
        n = 2
    ind = draw(indices(draw(hnp.array_shapes(min_dims=0, max_dims=2, min_side=0, max_side=3)), n))
    return a, ind, axis


@given(take_inputs())
def test_take(a_ind_axis):
    a, ind, axis = a_ind_axis
    check("take", [a, ind], [axis_arg(axis)], lambda: np.take(a, ind, axis=axis))


@st.composite
def take_along_axis_inputs(draw):
    a = draw(SMALL_SHAPES.flatmap(any_arrays))
    axis = draw(st.one_of(st.none(), st.integers(-a.ndim - 1, a.ndim)))
    if axis is None:
        n = a.size
        shape = draw(st.one_of(st.tuples(st.integers(0, 4)), SMALL_SHAPES))
    else:
        n = a.shape[axis] if -a.ndim <= axis < a.ndim else 2
        kind = draw(st.sampled_from(["broadcast", "broadcast", "random"]))
        if kind == "broadcast":
            shape = tuple(draw(st.sampled_from([d, 1])) for d in a.shape)
            if -a.ndim <= axis < a.ndim:
                shape = list(shape)
                shape[axis] = draw(st.integers(0, 3))
                shape = tuple(shape)
        else:
            shape = draw(SMALL_SHAPES)
    return a, draw(indices(shape, n)), axis


@given(take_along_axis_inputs())
def test_take_along_axis(a_ind_axis):
    a, ind, axis = a_ind_axis
    check("take_along_axis", [a, ind], [axis_arg(axis)],
          lambda: np.take_along_axis(a, ind, axis=axis))


@st.composite
def index_array_inputs(draw):
    a = draw(SMALL_SHAPES.flatmap(any_arrays))
    k = draw(st.integers(0, a.ndim))
    n = a.shape[k] if k < a.ndim else 2
    ind = draw(indices(draw(hnp.array_shapes(min_dims=0, max_dims=2, min_side=0, max_side=3)), n))
    return a, ind, k


@given(index_array_inputs())
def test_index_array(a_ind_k):
    a, ind, k = a_ind_k
    check("index_array", [a, ind], [k], lambda: a[(slice(None),) * k + (ind,)])


@st.composite
def mask_inputs(draw):
    a = draw(SMALL_SHAPES.flatmap(any_arrays))
    if draw(st.integers(0, 3)) > 0:
        shape = a.shape[:draw(st.integers(0, a.ndim))]
    else:
        shape = draw(SMALL_SHAPES)
    return a, draw(arrays(np.bool_, shape))


@given(mask_inputs())
def test_mask_index(a_mask):
    a, mask = a_mask
    check("mask_index", [a, mask], [], lambda: a[mask])
