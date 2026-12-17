"""Differential tests of `Numeric.NDArray.Edit`: append and delete (positions or Boolean mask), on
arrays of every data type, with and without an axis."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ALL_DTYPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=4)


def axis_arg(axis):
    return "none" if axis is None else str(axis)


@st.composite
def append_cases(draw):
    dt = draw(DTYPES)
    s = draw(SMALL_SHAPES)
    axis = draw(st.one_of(st.none(), st.integers(-len(s) - 1, len(s))))
    if axis is not None and -len(s) <= axis < len(s) and draw(st.booleans()):
        t = list(s)
        t[axis] = draw(st.integers(0, 3))
    else:
        t = draw(SMALL_SHAPES)
    return draw(arrays(dt, s)), draw(arrays(dt, tuple(t))), axis


@given(append_cases())
def test_append(case):
    a, v, axis = case
    check("append", [a, v], [axis_arg(axis)], lambda: np.append(a, v, axis=axis))


@st.composite
def delete_cases(draw):
    a = draw(SMALL_SHAPES.flatmap(lambda s: DTYPES.flatmap(lambda dt: arrays(dt, s))))
    axis = draw(st.one_of(st.none(), st.integers(-a.ndim - 1, a.ndim)))
    if draw(st.integers(0, 3)) == 0:
        n = a.size if axis is None else (a.shape[axis] if -a.ndim <= axis < a.ndim else 0)
        m = draw(st.integers(0, 5)) if draw(st.integers(0, 4)) == 0 else n
        return a, np.array(draw(st.lists(st.booleans(), min_size=m, max_size=m)), dtype=bool), axis
    return a, draw(st.lists(st.integers(-6, 6), max_size=5)), axis


@given(delete_cases())
def test_delete(case):
    a, obj, axis = case
    if isinstance(obj, np.ndarray):
        arg = "m:" + "".join("T" if x else "F" for x in obj)
        npobj = obj
    else:
        arg = ",".join(map(str, obj))
        npobj = np.array(obj, dtype=np.intp)
    check("delete", [a], [arg, axis_arg(axis)], lambda: np.delete(a, npobj, axis=axis))
