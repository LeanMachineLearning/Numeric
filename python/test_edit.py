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


@st.composite
def insert_cases(draw):
    dt = draw(DTYPES)
    a = draw(hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3).flatmap(
        lambda s: arrays(dt, s)))
    axis = draw(st.one_of(st.none(), st.integers(-a.ndim - 1, a.ndim)))
    if draw(st.booleans()):
        obj = draw(st.integers(-5, 5))
    else:
        obj = draw(st.lists(st.integers(-5, 5), max_size=4))
    v = draw(hnp.array_shapes(min_dims=0, max_dims=3, min_side=1, max_side=3).flatmap(
        lambda s: arrays(dt, s)))
    return a, obj, v, axis


@given(insert_cases())
def test_insert(case):
    a, obj, v, axis = case
    arg = f"s:{obj}" if isinstance(obj, int) else "l:" + ",".join(map(str, obj))
    npobj = obj if isinstance(obj, int) else np.array(obj, dtype=np.intp)
    check("insert", [a, v], [arg, axis_arg(axis)], lambda: np.insert(a, npobj, v, axis=axis))


def test_insert_examples():
    a = np.arange(6, dtype=np.int64).reshape(2, 3)
    one = np.array([1, 2, 3], dtype=np.int64)
    cases = [(one, "l:-5,1", np.array([9, 8]), "none", lambda: np.insert(one, [-5, 1], [9, 8])),
             (one, "l:3,0,3", np.array([7, 8, 9]), "none", lambda: np.insert(one, [3, 0, 3], [7, 8, 9])),
             (a, "s:1", np.array([7, 8]), "1", lambda: np.insert(a, 1, [7, 8], axis=1)),
             (a, "l:1", np.array([7, 8]), "1", lambda: np.insert(a, [1], [7, 8], axis=1)),
             (a, "l:0,2", np.array([[7], [8]]), "1", lambda: np.insert(a, [0, 2], [[7], [8]], axis=1)),
             (one, "l:0,1", np.array([[7, 8]]), "none", lambda: np.insert(one, [0, 1], [[7, 8]]))]
    for x, obj, v, axis, fn in cases:
        check("insert", [x, v.astype(np.int64)], [obj, axis], fn)
