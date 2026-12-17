"""Differential tests of assignment (`a[idx] = v`) and of NumPy's advanced indexing with several
arrays: `numeric-cli` against NumPy. Assignments return the updated array."""

import numpy as np
from hypothesis import assume, given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check, index_arg
from strategies import ALL_DTYPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SHAPES = hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=4)


def assigned(a, index, v):
    """NumPy's `a[index] = v`, on a copy of `a`."""
    b = a.copy()
    b[index] = v
    return b


@st.composite
def value_shapes(draw, target):
    """Shapes of values assigned to a selection of shape `target`: broadcastable ones (some axes set
    to `1`, leading axes dropped or added with length `1`), and arbitrary ones."""
    kind = draw(st.integers(0, 5))
    if kind == 0:
        return draw(hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3))
    shape = [draw(st.sampled_from([d, 1])) if kind > 1 else d for d in target]
    shape = shape[draw(st.integers(0, len(shape))):]
    if kind == 5:
        shape = [1] * draw(st.integers(1, 2)) + shape
    return tuple(shape)


ITEM = st.one_of(
    st.integers(-6, 6),
    st.builds(slice, st.none() | st.integers(-6, 6), st.none() | st.integers(-6, 6),
              st.none() | st.integers(-3, 3)),
    st.just(Ellipsis),
    st.none(),
)


@st.composite
def basic_index(draw, shape):
    """Valid basic indices, and arbitrary ones that NumPy may reject."""
    if draw(st.integers(0, 3)) > 0:
        return draw(hnp.basic_indices(shape, min_dims=0, allow_newaxis=True, allow_ellipsis=True))
    return tuple(draw(st.lists(ITEM, max_size=5)))


def selection_shape(a, index):
    try:
        return a[index].shape
    except (IndexError, ValueError, TypeError):
        return (2,)


@st.composite
def set_index_inputs(draw):
    dtype = draw(DTYPES)
    a = draw(arrays(dtype, draw(SHAPES)))
    index = draw(basic_index(a.shape))
    v = draw(arrays(dtype, draw(value_shapes(selection_shape(a, index)))))
    return a, index, v


def full_int_bool_quirk(a, index, v):
    """NumPy's `a[index] = v` with an index that selects a single entry converts `v` to a Python
    scalar; Python's `bool` takes any array of one entry, so boolean arrays accept a value with axes
    there, which Numeric rejects (see `setIndex?`)."""
    try:
        single = a[index].ndim == 0 and not isinstance(a[index], np.ndarray)
    except (IndexError, ValueError, TypeError):
        return False
    return a.dtype == np.bool_ and single and v.ndim > 0 and v.size == 1


@given(set_index_inputs())
def test_set_index(a_index_v):
    a, index, v = a_index_v
    assume(not full_int_bool_quirk(a, index, v))
    check("set_index", [a, v], [index_arg(index)], lambda: assigned(a, index, v))


@st.composite
def fill_index_inputs(draw):
    dtype = draw(DTYPES)
    a = draw(arrays(dtype, draw(SHAPES)))
    return a, draw(basic_index(a.shape)), draw(arrays(dtype, ()))


@given(fill_index_inputs())
def test_fill_index(a_index_x):
    a, index, x = a_index_x
    check("fill_index", [a, x], [index_arg(index)], lambda: assigned(a, index, x[()]))


def test_set_index_examples():
    a = np.arange(24.0).reshape(2, 3, 4)
    cases = [
        ((0, 1, 2), np.array(-1.0)),
        ((0, 1, 2), np.array([-1.0])),          # NumPy: a single entry needs a 0-d value
        ((0, 1, 2, Ellipsis), np.array([-1.0])),
        ((slice(None, None, -2),), np.arange(12.0).reshape(1, 3, 4)),
        ((Ellipsis, slice(1, None)), np.array([[[7.0, 8.0, 9.0]]])),
        ((None, 1), np.ones((1, 1, 3, 4))),
        ((slice(None),), np.ones((2, 2, 3, 4))),  # extra leading axis of length 2
        ((slice(0, 0),), np.ones((2,))),
        ((), np.array(5.0)),
    ]
    for index, v in cases:
        check("set_index", [a, v], [index_arg(index)], lambda: assigned(a, index, v))
    z = np.array(5.0)
    for index, v in [((), np.array([7.0])), ((Ellipsis,), np.array([[7.0]])),
                     ((None,), np.array([[7.0]]))]:
        check("set_index", [z, v], [index_arg(index)], lambda: assigned(z, index, v))


# --- Assignment through a boolean mask -----------------------------------------------------------

@st.composite
def mask_inputs(draw):
    dtype = draw(DTYPES)
    a = draw(arrays(dtype, draw(SHAPES)))
    k = draw(st.integers(0, a.ndim))
    if draw(st.integers(0, 7)) > 0:
        mask_shape = a.shape[:k]
    else:
        mask_shape = draw(hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3))
    mask = draw(arrays(np.bool_, mask_shape))
    return a, mask


def mask_selection_shape(a, mask):
    try:
        return a[mask].shape
    except (IndexError, ValueError, TypeError):
        return (2,)


@st.composite
def set_mask_inputs(draw):
    a, mask = draw(mask_inputs())
    v = draw(arrays(a.dtype, draw(value_shapes(mask_selection_shape(a, mask)))))
    return a, mask, v


@given(set_mask_inputs())
def test_set_mask(a_mask_v):
    a, mask, v = a_mask_v
    check("set_mask", [a, v, mask], [], lambda: assigned(a, mask, v))


@given(mask_inputs(), st.data())
def test_fill_mask(a_mask, data):
    a, mask = a_mask
    x = data.draw(arrays(a.dtype, ()))
    check("fill_mask", [a, x, mask], [], lambda: assigned(a, mask, x[()]))


# --- Assignment through an integer array along an axis -------------------------------------------

@st.composite
def index_array_inputs(draw):
    dtype = draw(DTYPES)
    a = draw(arrays(dtype, draw(SHAPES)))
    axis = draw(st.integers(0, a.ndim))
    n = a.shape[axis] if axis < a.ndim else 0
    ind_shape = draw(hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=4))
    # Mostly valid indices (negative ones and repeats included), sometimes out of range.
    lo, hi = (-n, n - 1) if draw(st.integers(0, 7)) > 0 and n > 0 else (-n - 2, n + 2)
    ind = draw(arrays(np.int64, ind_shape, st.integers(lo, hi)))
    return a, ind, axis


def array_index(ind, axis):
    return (slice(None),) * axis + (ind,)


@st.composite
def set_index_array_inputs(draw):
    a, ind, axis = draw(index_array_inputs())
    target = selection_shape(a, array_index(ind, axis))
    v = draw(arrays(a.dtype, draw(value_shapes(target))))
    return a, ind, axis, v


@given(set_index_array_inputs())
def test_set_index_array(inputs):
    a, ind, axis, v = inputs
    assume(not full_int_bool_quirk(a, array_index(ind, axis), v))
    check("set_index_array", [a, v, ind], [str(axis)],
          lambda: assigned(a, array_index(ind, axis), v))


@given(index_array_inputs(), st.data())
def test_fill_index_array(inputs, data):
    a, ind, axis = inputs
    x = data.draw(arrays(a.dtype, ()))
    check("fill_index_array", [a, x, ind], [str(axis)],
          lambda: assigned(a, array_index(ind, axis), x[()]))


def test_index_array_repeats():
    """With repeated indices, the last write wins, as in NumPy."""
    a = np.zeros((4, 3))
    ind = np.array([[1, 3], [1, -3]])
    v = np.arange(12.0).reshape(2, 2, 3)
    check("set_index_array", [a, v, ind], ["0"], lambda: assigned(a, (ind,), v))
    b = np.zeros((2, 5))
    ind = np.array([4, 0, 4, -1])
    w = np.array([1.0, 2.0, 3.0, 4.0])
    check("set_index_array", [b, w, ind], ["1"], lambda: assigned(b, (slice(None), ind), w))


# --- Indexing with several arrays ----------------------------------------------------------------

class Arr:
    """A reference to the `k`-th index array of a multi-index."""

    def __init__(self, k):
        self.k = k


def sub_shape(draw, target):
    """A shape that broadcasts to `target` (some axes set to 1, leading axes dropped), or an
    arbitrary small shape."""
    if draw(st.integers(0, 5)) == 0:
        return draw(hnp.array_shapes(min_dims=0, max_dims=2, min_side=1, max_side=3))
    shape = [draw(st.sampled_from([d, 1])) for d in target]
    return tuple(shape[draw(st.integers(0, len(shape))):])


@st.composite
def multi_index_inputs(draw):
    dtype = draw(DTYPES)
    a = draw(arrays(dtype, draw(SHAPES)))
    target = draw(hnp.array_shapes(min_dims=0, max_dims=2, min_side=1, max_side=3))
    items, arrs, consumed, ellipsis = [], [], 0, False
    for _ in range(draw(st.integers(1, 5))):
        kind = draw(st.integers(0, 6))
        if kind == 0:
            items.append(draw(st.integers(-4, 4)))
            consumed += 1
        elif kind == 1:
            items.append(draw(st.builds(slice, st.none() | st.integers(-4, 4),
                                        st.none() | st.integers(-4, 4),
                                        st.none() | st.integers(-2, 2).filter(lambda x: x != 0))))
            consumed += 1
        elif kind == 2:
            items.append(None)
        elif kind == 3 and not ellipsis:
            items.append(Ellipsis)
            ellipsis = True
        elif kind == 4 and consumed < a.ndim:
            k = draw(st.integers(1, a.ndim - consumed))
            items.append(Arr(len(arrs)))
            arrs.append(draw(arrays(np.bool_, a.shape[consumed:consumed + k])))
            consumed += k
        else:
            items.append(Arr(len(arrs)))
            arrs.append(draw(arrays(np.int64, sub_shape(draw, target), st.integers(-4, 4))))
            consumed += 1
    if not arrs:
        items.insert(draw(st.integers(0, len(items))), Arr(0))
        arrs.append(draw(arrays(np.int64, sub_shape(draw, target), st.integers(-4, 4))))
    return a, items, arrs


def multi_index_args(items, arrs):
    """NumPy's index tuple and the command-line index of the items."""
    np_index = tuple(arrs[it.k] if isinstance(it, Arr) else it for it in items)
    cli = ", ".join(f"@{it.k}" if isinstance(it, Arr) else index_arg((it,)) for it in items)
    return np_index, cli


@given(multi_index_inputs())
def test_multi_index(inputs):
    a, items, arrs = inputs
    np_index, cli = multi_index_args(items, arrs)
    check(f"multi_index_{len(arrs)}", [a, *arrs], [cli], lambda: a[np_index])


def test_multi_index_examples():
    """NumPy's placement of the broadcast axes: in place when the arrays are adjacent, first
    otherwise (a `newaxis`, a slice or an ellipsis, even of no axis, separates them)."""
    c = np.arange(5 * 3 * 4).reshape(5, 3, 4)
    i, j = np.array([0, 1]), np.array([1, 2])
    m = np.array([True, False, True, False])
    cases = [
        ([Arr(0), Arr(1)], [i, j]),
        ([slice(None), Arr(0), Arr(1)], [i, j]),
        ([Arr(0), slice(None), Arr(1)], [i, j]),
        ([slice(None), Arr(0), Ellipsis, Arr(1)], [i, j]),
        ([slice(None), Ellipsis, Arr(0), Arr(1)], [i, j]),
        ([Arr(0), None, Arr(1)], [i, j]),
        ([None, Arr(0), Arr(1)], [i, j]),
        ([1, slice(None), Arr(0)], [j]),
        ([slice(None), 1, Arr(0)], [j]),
        ([Arr(0), slice(None), Arr(1)], [np.array([0, 1]), m]),
        ([slice(None), Arr(0), Arr(1)], [np.array([0, 1]), np.array([[1], [2]])]),
        ([Arr(0)], [np.ones((5, 3), bool)]),
        ([Arr(0), slice(None, None, -1)], [np.array([[4, -5], [0, 2]])]),
        # NumPy accepts a boolean axis of length 0 against an axis of any length.
        ([Ellipsis, Arr(0)], [np.zeros(0, bool)]),
        ([Arr(0), slice(None), Arr(1)], [np.zeros(0, bool), np.ones(4, bool)]),
    ]
    for items, arrs in cases:
        np_index, cli = multi_index_args(items, arrs)
        check(f"multi_index_{len(arrs)}", [c, *arrs], [cli], lambda: c[np_index])
