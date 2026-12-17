"""Differential tests of `Numeric.NDArray.Split` (split, array_split, hsplit, vsplit, dsplit) and
`Numeric.NDArray.Dims` (atleast_1d/2d/3d, ravel, swapaxes, vstack, hstack, dstack, column_stack), on
arrays of every data type."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from harness_multi import check_multi
from strategies import ALL_DTYPES, SHAPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=5)


def any_arrays(shape):
    return DTYPES.flatmap(lambda dt: arrays(dt, shape))


ANY = SMALL_SHAPES.flatmap(any_arrays)


# --- splits --------------------------------------------------------------------------------------

@st.composite
def sections(draw, min_count):
    """A number of sections or a list of division points, as for NumPy and as for the CLI."""
    if draw(st.booleans()):
        s = draw(st.integers(min_count, 6))
        return s, f"n:{s}"
    ps = draw(st.lists(st.integers(-7, 7), max_size=4))
    return ps, "p:" + ",".join(map(str, ps))


@st.composite
def split_inputs(draw, min_count):
    a = draw(ANY)
    sec = draw(sections(min_count))
    return a, sec, draw(st.integers(-a.ndim - 1, a.ndim))


@given(split_inputs(0))
def test_array_split(inp):
    a, (sec, arg), axis = inp
    check_multi("array_split", [a], [arg, axis], lambda: np.array_split(a, sec, axis=axis))


@given(split_inputs(1))
def test_split(inp):
    a, (sec, arg), axis = inp
    check_multi("split", [a], [arg, axis], lambda: np.split(a, sec, axis=axis))


@given(ANY, sections(1))
def test_hsplit(a, sec_arg):
    sec, arg = sec_arg
    check_multi("hsplit", [a], [arg], lambda: np.hsplit(a, sec))


@given(ANY, sections(1))
def test_vsplit(a, sec_arg):
    sec, arg = sec_arg
    check_multi("vsplit", [a], [arg], lambda: np.vsplit(a, sec))


@given(ANY, sections(1))
def test_dsplit(a, sec_arg):
    sec, arg = sec_arg
    check_multi("dsplit", [a], [arg], lambda: np.dsplit(a, sec))


def test_split_examples():
    a = np.arange(10, dtype=np.int64)
    check_multi("array_split", [a], ["n:3", 0], lambda: np.array_split(a, 3))
    check_multi("split", [a], ["p:3,-2,20", 0], lambda: np.split(a, [3, -2, 20]))
    check_multi("split", [a], ["p:", 0], lambda: np.split(a, []))
    check_multi("split", [a], ["n:3", 0], lambda: np.split(a, 3))
    m = np.arange(24, dtype=np.float64).reshape(2, 3, 4)
    check_multi("array_split", [m], ["n:3", -1], lambda: np.array_split(m, 3, axis=-1))
    check_multi("dsplit", [m], ["n:2"], lambda: np.dsplit(m, 2))


# --- axes ----------------------------------------------------------------------------------------

@given(ANY)
def test_atleast(a):
    check("atleast_1d", [a], [], lambda: np.atleast_1d(a))
    check("atleast_2d", [a], [], lambda: np.atleast_2d(a))
    check("atleast_3d", [a], [], lambda: np.atleast_3d(a))
    check("ravel", [a], [], lambda: np.ravel(a))


@given(ANY, st.integers(-5, 4), st.integers(-5, 4))
def test_swapaxes(a, a1, a2):
    check("swapaxes", [a], [a1, a2], lambda: np.swapaxes(a, a1, a2))


# --- stacking ------------------------------------------------------------------------------------

@st.composite
def stack_inputs(draw):
    """Arrays of one data type, often of shapes that differ only along one axis."""
    dt = draw(DTYPES)
    s = draw(hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3))
    n = draw(st.integers(0, 4))
    vary = draw(st.integers(-1, max(len(s) - 1, -1)))
    shapes = []
    for _ in range(n):
        if draw(st.integers(0, 4)) == 0:
            shapes.append(draw(hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3)))
        elif vary >= 0:
            t = list(s)
            t[vary] = draw(st.integers(0, 3))
            shapes.append(tuple(t))
        else:
            shapes.append(s)
    return [draw(arrays(dt, t)) for t in shapes]


@given(stack_inputs())
def test_vstack(xs):
    check("vstack", xs, [], lambda: np.vstack(xs))


@given(stack_inputs())
def test_hstack(xs):
    check("hstack", xs, [], lambda: np.hstack(xs))


@given(stack_inputs())
def test_dstack(xs):
    check("dstack", xs, [], lambda: np.dstack(xs))


@given(stack_inputs())
def test_column_stack(xs):
    check("column_stack", xs, [], lambda: np.column_stack(xs))
