"""Checks the model of NumPy's summation order (`pairwise_model.py`) bit for bit against NumPy.

These tests do not run Numeric: they pin down the order that Numeric's specification of `sum`
follows (`PAIRWISE.md`). The data spread over many orders of magnitude, so that a different order of
the additions gives a different result.
"""
import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

import pairwise_model as pm
from harness import assert_same

# Overflows, NaNs and empty means warn, as intended.
pytestmark = pytest.mark.filterwarnings("ignore::RuntimeWarning")

REAL = [np.float64, np.float32]
COMPLEX = [np.complex128, np.complex64]

LENGTHS = (list(range(0, 21)) + list(range(60, 70)) + list(range(120, 137)) + list(range(250, 262))
           + [511, 512, 513, 1000, 1031, 8191, 8192, 8193, 16384, 16385, 20000])


def spread(rng, shape, dtype):
    """Random values whose magnitudes range from 1e-8 to 1e8."""
    n = int(np.prod(shape, dtype=np.int64))

    def part():
        return rng.standard_normal(n) * 10.0 ** rng.integers(-8, 9, n)

    x = part() + 1j * part() if np.dtype(dtype).kind == "c" else part()
    return x.astype(dtype).reshape(shape)


def spread_ints(rng, shape, dtype):
    """Random integers of all bit lengths, whose sums in a float type are rounded."""
    n = int(np.prod(shape, dtype=np.int64))
    top = np.iinfo(dtype).bits - 2
    bits = rng.integers(0, top + 1, n)
    x = rng.integers(-(2 ** top), 2 ** top, n, dtype=np.int64) >> (top - bits)
    return x.astype(dtype).reshape(shape)


@pytest.mark.parametrize("dtype", REAL + COMPLEX)
def test_lengths(dtype):
    rng = np.random.default_rng(0)
    for n in LENGTHS:
        a = spread(rng, (n,), dtype)
        assert_same(np.asarray(pm.add_reduce(a)), np.sum(a))


# Shapes and axes whose iteration differs: the reduced axes inner or not, contiguous or not, and
# axes of length 1, which NumPy's iterator drops.
CASES = [((3, 20000), None), ((3, 20000), 1), ((3, 20000), 0), ((20000, 3), 0), ((20000, 3), 1),
         ((20000, 1), 0), ((1, 20000), 1), ((200, 300), 0), ((200, 300), 1), ((200, 300), None),
         ((40, 50, 60), (0, 2)), ((40, 50, 60), (1, 2)), ((40, 50, 60), (0, 1)), ((40, 50, 60), 1),
         ((40, 1, 60), (0, 2)), ((40, 50, 1), 1), ((40, 50, 1), (0, 1)), ((5, 3000, 7), (0, 2)),
         ((9000, 2), 0), ((2, 9000, 2), 1), ((2, 9000, 2), (1, 2)), ((3, 4, 20000), (0, 2)),
         ((100, 1000), (0, 1)), ((5, 3000), 1), ((17, 1000), 1), ((4, 1, 300, 1), (0, 2)),
         ((300, 1, 1), (0,)), ((2, 3, 1, 200), (1, 3))]


@pytest.mark.parametrize("dtype", REAL + COMPLEX)
def test_axes(dtype):
    rng = np.random.default_rng(1)
    for shape, axis in CASES:
        a = spread(rng, shape, dtype)
        for keepdims in (False, True):
            assert_same(np.asarray(pm.add_reduce(a, axis, keepdims)),
                        np.sum(a, axis=axis, keepdims=keepdims))


CASTS = [(np.float32, np.float64), (np.float64, np.float32), (np.int64, np.float64),
         (np.int64, np.float32), (np.int32, np.float32), (np.complex64, np.complex128),
         (np.complex128, np.complex64)]


@pytest.mark.parametrize("src,dst", CASTS)
def test_casts(src, dst):
    # With a cast, NumPy buffers the entries: each run is summed in pieces of 8192 entries.
    rng = np.random.default_rng(2)
    for shape, axis in CASES + [((24577,), None), ((16385,), None), ((10000,), None)]:
        if np.dtype(src).kind == "i":
            a = spread_ints(rng, shape, src)
        else:
            a = spread(rng, shape, src)
        assert_same(np.asarray(pm.add_reduce(a, axis, dtype=dst)), np.sum(a, axis=axis, dtype=dst))


@pytest.mark.parametrize("dtype", REAL + COMPLEX)
def test_special_values(dtype):
    t = np.dtype(dtype).type
    for n in [0, 1, 2, 7, 8, 9, 15, 16, 17, 127, 128, 129, 130, 300]:
        # The sum of `-0.0`s is `0.0`: the pairwise sum is `-0.0`, added to the initial `0.0`.
        a = np.full(n, t(complex(-0.0, -0.0)) if np.dtype(dtype).kind == "c" else t(-0.0))
        assert_same(np.asarray(pm.add_reduce(a)), np.sum(a))
    rng = np.random.default_rng(3)
    for _ in range(200):
        n = int(rng.integers(0, 300))
        a = spread(rng, (n,), dtype)
        for v in [np.inf, -np.inf, np.nan, -0.0, 0.0, 1e300]:
            a[rng.random(n) < 0.05] = v
        assert_same(np.asarray(pm.add_reduce(a)), np.sum(a))


@st.composite
def arrays_axes(draw, dtypes):
    dt = draw(st.sampled_from(dtypes))
    shape = draw(hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=20).filter(
        lambda s: np.prod(s, dtype=np.int64) <= 3000))
    seed = draw(st.integers(0, 2 ** 32 - 1))
    a = spread(np.random.default_rng(seed), shape, dt)
    nd = len(shape)
    if nd == 0 or draw(st.booleans()):
        axis = None
    else:
        axis = tuple(draw(st.lists(st.integers(-nd, nd - 1), min_size=1, max_size=nd,
                                   unique_by=lambda k: k % nd)))
    return a, axis


@given(arrays_axes(REAL + COMPLEX), st.booleans())
def test_random(a_axis, keepdims):
    a, axis = a_axis
    assert_same(np.asarray(pm.add_reduce(a, axis, keepdims)),
                np.sum(a, axis=axis, keepdims=keepdims))
    assert_same(np.asarray(pm.add_reduce(a, axis, keepdims)),
                np.add.reduce(a, axis=axis, keepdims=keepdims))


@given(arrays_axes(REAL + [np.int64]), st.booleans())
def test_mean(a_axis, keepdims):
    a, axis = a_axis
    assert_same(np.asarray(pm.mean(a, axis, keepdims)), np.mean(a, axis=axis, keepdims=keepdims))


@given(arrays_axes(REAL + [np.int64]), st.integers(0, 2), st.booleans(), st.booleans())
def test_var_std(a_axis, ddof, keepdims, std):
    a, axis = a_axis
    fn = np.std if std else np.var
    model = pm.std if std else pm.var
    assert_same(np.asarray(model(a, axis, ddof, keepdims)),
                fn(a, axis=axis, ddof=ddof, keepdims=keepdims))


@given(arrays_axes(REAL), st.booleans(), st.integers(0, 2 ** 32 - 1))
def test_nansum_nanmean(a_axis, keepdims, seed):
    a, axis = a_axis
    a = a.copy()
    a[np.random.default_rng(seed).random(a.shape) < 0.2] = np.nan
    assert_same(np.asarray(pm.nansum(a, axis, keepdims)), np.nansum(a, axis=axis, keepdims=keepdims))
    assert_same(np.asarray(pm.nanmean(a, axis, keepdims)),
                np.nanmean(a, axis=axis, keepdims=keepdims))


@pytest.mark.parametrize("dtype", REAL + [np.int64])
def test_mean_var_long(dtype):
    rng = np.random.default_rng(4)
    for shape, axis in CASES:
        a = spread_ints(rng, shape, dtype) if dtype == np.int64 else spread(rng, shape, dtype)
        assert_same(np.asarray(pm.mean(a, axis)), np.mean(a, axis=axis))
        assert_same(np.asarray(pm.var(a, axis, 1)), np.var(a, axis=axis, ddof=1))
