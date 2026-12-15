"""Differential tests of `Numeric.NDArray.Set`: unique_values, unique_counts, unique_inverse,
unique_all and isin.

NumPy 2's array API set functions do not treat NaNs as equal (`equal_nan=False`): each NaN is a
unique value of its own. `unique_values` returns its values in an unspecified order (NumPy uses a
hash table for integers); Numeric sorts them, so the test sorts NumPy's. `unique_counts` and
`unique_inverse` sort with an unstable sort, so which of `0.0` and `-0.0` represents their unique
value is unspecified: their tests use no `-0.0`. `unique_all` sorts stably, so the first occurrence
represents each unique value, as in Numeric. For the same reason, the numbers that `unique_inverse`
gives to the NaNs are unspecified."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st

from harness import assert_same, check
from harness_multi import check_multi
from strategies import ALL_DTYPES, ANY_FLOAT, SHAPES, arrays

FEW_FLOATS = st.sampled_from([0.0, -0.0, 1.0, -1.0, 2.5, np.inf, -np.inf, np.nan])
DTYPES = st.sampled_from(ALL_DTYPES)


def set_arrays(shape, negative_zero=True):
    floats = st.one_of(arrays(np.float64, shape, ANY_FLOAT), arrays(np.float64, shape, FEW_FLOATS))
    if not negative_zero:
        floats = floats.map(lambda a: np.where(a == 0, 0.0, a))
    return st.one_of(floats,
                     arrays(np.int64, shape, st.integers(-3, 3)),
                     DTYPES.flatmap(lambda dt: arrays(dt, shape)).map(
                         lambda a: a if negative_zero or a.dtype.kind != "f"
                         else np.where(a == 0, a.dtype.type(0), a)))


@given(SHAPES.flatmap(lambda s: set_arrays(s, negative_zero=False)))
def test_unique_values(a):
    check("unique_values", [a], [], lambda: np.sort(np.unique_values(a)))


@given(SHAPES.flatmap(lambda s: set_arrays(s, negative_zero=False)))
def test_unique_counts(a):
    check_multi("unique_counts", [a], [], lambda: np.unique_counts(a))


def same_inverse(got, expected):
    """The same values, and the same inverse indices except that the NaNs, each a unique value of its
    own, may be numbered in another order: NumPy finds them with an unstable sort."""
    assert len(got) == len(expected) == 2
    assert_same(got[0], expected[0])
    g, e = got[1], expected[1]
    assert g.dtype == e.dtype and g.shape == e.shape, (g, e)
    values = expected[0]
    nan_value = np.isnan(values[e]) if values.dtype.kind == "f" else np.zeros(e.shape, bool)
    assert np.array_equal(g[~nan_value], e[~nan_value]), (g, e)
    assert np.array_equal(np.sort(g[nan_value]), np.sort(e[nan_value])), (g, e)


@given(SHAPES.flatmap(lambda s: set_arrays(s, negative_zero=False)))
def test_unique_inverse(a):
    check_multi("unique_inverse", [a], [], lambda: np.unique_inverse(a), compare=same_inverse)


@given(SHAPES.flatmap(set_arrays))
def test_unique_all(a):
    check_multi("unique_all", [a], [], lambda: np.unique_all(a))


@given(DTYPES.flatmap(lambda dt: st.tuples(
    SHAPES.flatmap(lambda s: arrays(dt, s)), SHAPES.flatmap(lambda s: arrays(dt, s)))),
    st.booleans())
def test_isin_any(x1_x2, invert):
    x1, x2 = x1_x2
    check("isin", [x1, x2], [str(invert).lower()], lambda: np.isin(x1, x2, invert=invert))


@given(st.tuples(SHAPES.flatmap(lambda s: arrays(np.float64, s, FEW_FLOATS)),
                 SHAPES.flatmap(lambda s: arrays(np.float64, s, FEW_FLOATS))),
       st.booleans())
def test_isin_floats(x1_x2, invert):
    x1, x2 = x1_x2
    check("isin", [x1, x2], [str(invert).lower()], lambda: np.isin(x1, x2, invert=invert))
