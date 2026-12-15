"""Differential tests of the statistical functions against NumPy.

`max`, `min`, `argmax`, `argmin`, `cumulative_sum` and `cumulative_prod` are compared bit for bit on
arbitrary values: NumPy's accumulations add from left to right, as the specification does. `mean`,
`var` and `std` are compared bit for bit on small integers, where every partial sum is exact, so that
NumPy's pairwise summation gives the same result as Numeric's left fold. For `var` and `std` the
lengths of the axes are `0`, `1`, `2` or `4`: the means are then dyadic, and the squared deviations
and their sums are exact too.
"""

import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check
from strategies import SHAPES, SMALL_INT_FLOAT, arrays, axes_for

ALL_DTYPES = [np.bool_, np.int8, np.int16, np.int32, np.int64, np.uint8, np.uint16, np.uint32,
              np.uint64, np.float32, np.float64]


def arg(x):
    """The command-line form of a scalar argument."""
    return "none" if x is None else str(x).lower()


# --- max and min ---------------------------------------------------------------------------------

@pytest.mark.parametrize("op", ["max", "min"])
@given(st.sampled_from(ALL_DTYPES).flatmap(lambda dt: SHAPES.flatmap(
    lambda s: st.tuples(arrays(dt, s), axes_for(len(s))))), st.booleans())
def test_max_min(op, a_axes, keepdims):
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    check(op, [a], [axes_arg(axes), arg(keepdims)],
          lambda: getattr(np, op)(a, axis=ax, keepdims=keepdims))


@pytest.mark.parametrize("op", ["max", "min"])
def test_max_min_signed_zeros_and_nan(op):
    # NaNs propagate; on ties the later entry wins, as in a left fold with `maximum`.
    for values in [[0.0, -0.0], [-0.0, 0.0], [-0.0, 0.0, -0.0], [1.0, np.nan, 2.0], [np.nan, -1.0]]:
        a = np.array(values)
        check(op, [a], ["none", "false"], lambda: getattr(np, op)(a))


# --- argmax and argmin ---------------------------------------------------------------------------

@pytest.mark.parametrize("op", ["argmax", "argmin"])
@given(st.sampled_from(ALL_DTYPES).flatmap(lambda dt: SHAPES.flatmap(
    lambda s: st.tuples(arrays(dt, s), st.none() | st.integers(-len(s) - 1, len(s))))),
    st.booleans())
def test_argmax_argmin(op, a_axis, keepdims):
    a, axis = a_axis
    check(op, [a], [arg(axis), arg(keepdims)],
          lambda: getattr(np, op)(a, axis=axis, keepdims=keepdims))


@pytest.mark.parametrize("op", ["argmax", "argmin"])
@given(SHAPES.flatmap(lambda s: st.tuples(
    arrays(np.float64, s, st.sampled_from([0.0, -0.0, 1.0, -1.0, np.nan])),
    st.none() | st.integers(-len(s), max(len(s) - 1, 0)))))
def test_argmax_argmin_ties(op, a_axis):
    # Few distinct values: ties, signed zeros and NaNs are frequent.
    a, axis = a_axis
    check(op, [a], [arg(axis), "false"], lambda: getattr(np, op)(a, axis=axis))


# --- mean, var and std ---------------------------------------------------------------------------

def small_integers(shapes):
    return shapes.flatmap(lambda s: st.tuples(
        st.one_of(arrays(np.float64, s, SMALL_INT_FLOAT),
                  arrays(np.float32, s, SMALL_INT_FLOAT),
                  arrays(np.int64, s, st.integers(-1000, 1000))),
        axes_for(len(s))))


@pytest.mark.filterwarnings("ignore::RuntimeWarning")  # mean of empty fibers
@given(small_integers(SHAPES), st.booleans())
def test_mean(a_axes, keepdims):
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    with np.errstate(all="ignore"):
        check("mean", [a], [axes_arg(axes), arg(keepdims)],
              lambda: np.mean(a, axis=ax, keepdims=keepdims))


# Axes of length 0, 1, 2 or 4: the number of entries of a fiber is a power of two.
POW2_SHAPES = st.lists(st.sampled_from([0, 1, 2, 4]), max_size=4).map(tuple)


@pytest.mark.filterwarnings("ignore::RuntimeWarning")  # degrees of freedom <= 0
@pytest.mark.parametrize("op", ["var", "std"])
@given(small_integers(POW2_SHAPES).filter(lambda a_axes: a_axes[0].dtype != np.float32),
       st.sampled_from([0, 1, 2, 0.5, -1]), st.booleans())
def test_var_std(op, a_axes, correction, keepdims):
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    with np.errstate(all="ignore"):
        check(op, [a], [axes_arg(axes), str(correction), arg(keepdims)],
              lambda: getattr(np, op)(a, axis=ax, correction=correction, keepdims=keepdims))


# --- cumulative_sum and cumulative_prod ----------------------------------------------------------

@pytest.mark.parametrize("op", ["cumulative_sum", "cumulative_prod"])
@given(st.sampled_from([np.int64, np.uint64, np.float32, np.float64]).flatmap(
    lambda dt: SHAPES.flatmap(lambda s: st.tuples(
        arrays(dt, s), st.none() | st.integers(-len(s) - 1, len(s))))),
    st.booleans())
def test_cumulative(op, a_axis, include_initial):
    a, axis = a_axis
    with np.errstate(all="ignore"):
        check(op, [a], [arg(axis), arg(include_initial)],
              lambda: getattr(np, op)(a, axis=axis, include_initial=include_initial))


@pytest.mark.parametrize("op", ["cumulative_sum", "cumulative_prod"])
def test_cumulative_negative_zero(op):
    # The first entry is not added to `0` (or multiplied by `1`): the result starts with `-0.0`.
    for include_initial in [False, True]:
        a = np.array([-0.0, -0.0])
        check(op, [a], ["none", arg(include_initial)],
              lambda: getattr(np, op)(a, include_initial=include_initial))


@given(hnp.array_shapes(min_dims=1, max_dims=3, min_side=0, max_side=5).flatmap(
    lambda s: st.tuples(arrays(np.float64, s, SMALL_INT_FLOAT), st.integers(0, len(s) - 1))))
def test_cumulative_sum_small(a_axis):
    a, axis = a_axis
    check("cumulative_sum", [a], [str(axis), "false"], lambda: np.cumulative_sum(a, axis=axis))
