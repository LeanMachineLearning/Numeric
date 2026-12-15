"""Differential tests of `Numeric.NDArray.Join`: concat, stack, unstack, tile, repeat, squeeze, flip,
roll and moveaxis, on arrays of every data type."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check
from harness_multi import check_multi
from strategies import ALL_DTYPES, SHAPES, arrays, axes_for

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3)


def any_arrays(shape):
    return DTYPES.flatmap(lambda dt: arrays(dt, shape))


def ints_arg(xs):
    return ",".join(map(str, xs))


# --- concat and stack ----------------------------------------------------------------------------

@st.composite
def concat_inputs(draw):
    dt = draw(DTYPES)
    s = draw(SMALL_SHAPES)
    n = draw(st.integers(0, 4))
    kind = draw(st.sampled_from(["valid", "valid", "random"]))
    axis = draw(st.one_of(st.none(), st.integers(-len(s) - 1, len(s))))
    shapes = []
    for _ in range(n):
        if kind == "valid" and axis is not None and -len(s) <= axis < len(s):
            t = list(s)
            t[axis] = draw(st.integers(0, 3))
            shapes.append(tuple(t))
        elif kind == "valid":
            shapes.append(s)
        else:
            shapes.append(draw(SMALL_SHAPES))
    return [draw(arrays(dt, t)) for t in shapes], axis


@given(concat_inputs())
def test_concat(xs_axis):
    xs, axis = xs_axis
    check("concat", xs, ["none" if axis is None else axis], lambda: np.concat(xs, axis=axis))


@st.composite
def stack_inputs(draw):
    dt = draw(DTYPES)
    s = draw(SMALL_SHAPES)
    n = draw(st.integers(0, 4))
    same = draw(st.integers(0, 3)) > 0
    xs = [draw(arrays(dt, s if same else draw(SMALL_SHAPES))) for _ in range(n)]
    return xs, draw(st.integers(-len(s) - 2, len(s) + 1))


@given(stack_inputs())
def test_stack(xs_axis):
    xs, axis = xs_axis
    check("stack", xs, [axis], lambda: np.stack(xs, axis=axis))


@given(SHAPES.flatmap(lambda s: st.tuples(any_arrays(s), st.integers(-len(s) - 1, len(s)))))
def test_unstack(a_axis):
    a, axis = a_axis
    check_multi("unstack", [a], [axis], lambda: np.unstack(a, axis=axis))


# --- tile and repeat -----------------------------------------------------------------------------

@given(SMALL_SHAPES.flatmap(any_arrays),
       st.lists(st.integers(-1, 3), max_size=4).filter(lambda r: sum(x < 0 for x in r) <= 1))
def test_tile(a, reps):
    check("tile", [a], [ints_arg(reps)], lambda: np.tile(a, tuple(reps)))


@st.composite
def repeat_inputs(draw):
    a = draw(SMALL_SHAPES.flatmap(any_arrays))
    axis = draw(st.one_of(st.none(), st.integers(-a.ndim - 1, a.ndim)))
    if axis is None:
        n = a.size
    elif a.ndim == 0:
        n = 1
    elif -a.ndim <= axis < a.ndim:
        n = a.shape[axis]
    else:
        n = 0
    kind = draw(st.sampled_from(["full", "one", "random"]))
    if kind == "full":
        reps = draw(st.lists(st.integers(0, 3), min_size=n, max_size=n))
    elif kind == "one":
        reps = [draw(st.integers(0, 3))]
    else:
        reps = draw(st.lists(st.integers(-1, 3), max_size=4))
    return a, reps, axis


@given(repeat_inputs())
def test_repeat(a_reps_axis):
    a, reps, axis = a_reps_axis
    check("repeat", [a], [ints_arg(reps), "none" if axis is None else axis],
          lambda: np.repeat(a, reps, axis=axis))


# --- squeeze, flip, roll, moveaxis ---------------------------------------------------------------

@given(hnp.array_shapes(min_dims=0, max_dims=4, min_side=1, max_side=2).flatmap(
    lambda s: st.tuples(any_arrays(s), axes_for(len(s)))))
def test_squeeze(a_axes):
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    check("squeeze", [a], [axes_arg(axes)], lambda: np.squeeze(a, axis=ax))


@given(SHAPES.flatmap(lambda s: st.tuples(any_arrays(s), axes_for(len(s)))))
def test_flip(a_axes):
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    check("flip", [a], [axes_arg(axes)], lambda: np.flip(a, axis=ax))


@given(SHAPES.flatmap(lambda s: st.tuples(
    any_arrays(s),
    st.lists(st.integers(-7, 7), max_size=3),
    st.one_of(st.none(), st.lists(st.integers(-len(s) - 1, len(s)), max_size=3)))))
def test_roll(a_shift_axes):
    a, shift, axes = a_shift_axes
    ax = None if axes is None else tuple(axes)
    check("roll", [a], [ints_arg(shift), axes_arg(axes)],
          lambda: np.roll(a, tuple(shift), axis=ax))


@given(SHAPES.flatmap(lambda s: st.tuples(
    any_arrays(s),
    st.lists(st.integers(-len(s) - 1, len(s)), max_size=len(s) + 1),
    st.lists(st.integers(-len(s) - 1, len(s)), max_size=len(s) + 1))))
def test_moveaxis(a_src_dst):
    a, src, dst = a_src_dst
    check("moveaxis", [a], [ints_arg(src), ints_arg(dst)],
          lambda: np.moveaxis(a, tuple(src), tuple(dst)))


@given(SHAPES.flatmap(lambda s: st.tuples(any_arrays(s), st.permutations(range(len(s))))))
def test_moveaxis_valid(a_perm):
    a, perm = a_perm
    k = len(perm) // 2
    src, dst = list(range(k)), list(perm[:k])
    check("moveaxis", [a], [ints_arg(src), ints_arg(dst)], lambda: np.moveaxis(a, src, dst))
