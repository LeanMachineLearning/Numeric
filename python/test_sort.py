"""Differential tests of `Numeric.NDArray.Sort`: sort and argsort, ascending and descending.

NumPy's default sort is not stable: entries that compare as equal but differ (`-0.0` and `0.0`) can
come in any order, and so can the positions returned by `argsort`. Numeric's sorts are always
stable, which the array API allows, so NumPy runs with `stable=True`."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ANY_FLOAT, SHAPES, arrays

# Few distinct values, so that lanes have ties.
FEW_FLOATS = st.sampled_from([0.0, -0.0, 1.0, -1.0, 2.5, np.inf, -np.inf, np.nan])
ORDERED_DTYPES = [np.bool_, np.int8, np.int16, np.int32, np.int64,
                  np.uint8, np.uint16, np.uint32, np.uint64, np.float32, np.float64]


def ordered_arrays(shape):
    return st.one_of(
        arrays(np.float64, shape, ANY_FLOAT),
        arrays(np.float64, shape, FEW_FLOATS),
        arrays(np.int64, shape, st.integers(-3, 3)),
        st.sampled_from(ORDERED_DTYPES).flatmap(lambda dt: arrays(dt, shape)),
    )


def axis_arg(axis):
    return "none" if axis is None else str(axis)


@given(SHAPES.flatmap(lambda s: st.tuples(
    ordered_arrays(s), st.one_of(st.none(), st.integers(-len(s) - 1, len(s))))),
    st.booleans(), st.booleans())
def test_sort(a_axis, descending, stable):
    a, axis = a_axis
    check("sort", [a], [axis_arg(axis), str(descending).lower(), str(stable).lower()],
          lambda: np.sort(a, axis=axis, stable=True, descending=descending))


@given(SHAPES.flatmap(lambda s: st.tuples(
    ordered_arrays(s), st.one_of(st.none(), st.integers(-len(s) - 1, len(s))))),
    st.booleans(), st.booleans())
def test_argsort(a_axis, descending, stable):
    a, axis = a_axis
    check("argsort", [a], [axis_arg(axis), str(descending).lower(), str(stable).lower()],
          lambda: np.argsort(a, axis=axis, stable=True, descending=descending))


@given(hnp.array_shapes(min_dims=1, max_dims=1, min_side=0, max_side=200).flatmap(
    lambda s: arrays(np.float64, s, FEW_FLOATS)), st.booleans())
def test_sort_long_lanes(a, descending):
    check("sort", [a], ["-1", str(descending).lower(), "true"],
          lambda: np.sort(a, stable=True, descending=descending))
    check("argsort", [a], ["-1", str(descending).lower(), "true"],
          lambda: np.argsort(a, stable=True, descending=descending))
