"""Differential tests of NumPy's summation order (`python/PAIRWISE.md`): `sum` (with and without a
`dtype`), `mean`, `var`, `std`, `trace` and `nansum`, compared bit for bit on values whose sums are
rounded, so that a different order of the additions gives a different result.

The values spread over many orders of magnitude (`spread`), with infinities, NaNs and signed zeros
mixed in; the lengths reach the blocks (8 to 128 entries), the recursion (more than 128) and NumPy's
buffer (more than 8192 entries, with a cast).
"""
import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check
from test_keywords import dtype_arg, numpy_call

FLOATS = [np.float64, np.float32]
COMPLEX = [np.complex128, np.complex64]

# Overflows, NaNs and empty means warn, as intended.
pytestmark = pytest.mark.filterwarnings("ignore::RuntimeWarning")


def spread(rng, shape, dtype, special=0.0):
    """Random values whose magnitudes range from 1e-8 to 1e8, a fraction `special` of them replaced
    by infinities, NaNs and signed zeros."""
    n = int(np.prod(shape, dtype=np.int64))

    def part():
        x = rng.standard_normal(n) * 10.0 ** rng.integers(-8, 9, n)
        mask = rng.random(n) < special
        x[mask] = rng.choice([np.inf, -np.inf, np.nan, 0.0, -0.0], mask.sum())
        return x

    x = part() + 1j * part() if np.dtype(dtype).kind == "c" else part()
    with np.errstate(over="ignore"):
        return x.astype(dtype).reshape(shape)


def spread_ints(rng, shape, dtype):
    """Random integers of all bit lengths, whose sums in a float type are rounded."""
    n = int(np.prod(shape, dtype=np.int64))
    top = np.iinfo(dtype).bits - 2
    bits = rng.integers(0, top + 1, n)
    x = rng.integers(-(2 ** top), 2 ** top, n, dtype=np.int64) >> (top - bits)
    return x.astype(dtype).reshape(shape)


@st.composite
def arrays_axes(draw, dtypes, max_side=20, max_size=3000):
    """An array of one of `dtypes` with spread values, and `None` or valid distinct axes."""
    dt = draw(st.sampled_from(dtypes))
    shape = draw(hnp.array_shapes(min_dims=0, max_dims=4, min_side=0, max_side=max_side).filter(
        lambda s: np.prod(s, dtype=np.int64) <= max_size))
    rng = np.random.default_rng(draw(st.integers(0, 2 ** 32 - 1)))
    if np.dtype(dt).kind == "i":
        a = spread_ints(rng, shape, dt)
    else:
        a = spread(rng, shape, dt, special=draw(st.sampled_from([0.0, 0.0, 0.02])))
    nd = len(shape)
    if nd == 0 or draw(st.booleans()):
        return a, None
    return a, draw(st.lists(st.integers(-nd, nd - 1), min_size=1, max_size=nd,
                            unique_by=lambda k: k % nd))


def axis_kw(axes):
    return None if axes is None else tuple(axes)


# Shapes and axes whose iteration differs in NumPy: the reduced axes inner or not, consecutive or
# not, axes of length 1, and runs longer than NumPy's buffer.
CASES = [((20000,), None), ((3, 9000), [1]), ((3, 9000), [0]), ((9000, 3), [0]), ((200, 300), None),
         ((200, 300), [0]), ((200, 300), [1]), ((40, 50, 60), [0, 2]), ((40, 50, 60), [1, 2]),
         ((40, 1, 60), [0, 2]), ((40, 50, 1), [1]), ((5, 300, 7), [0, 2]), ((2, 9000, 2), [1, 2]),
         ((2, 3, 1, 200), [1, 3]), ((129,), None), ((128,), None), ((7,), None), ((8,), None),
         ((0,), None), ((3, 0), [1])]


# --- sum -----------------------------------------------------------------------------------------

@given(arrays_axes(FLOATS + COMPLEX + [np.int64]), st.booleans())
def test_sum(a_axes, keepdims):
    a, axes = a_axes
    check("sum_dtype", [a], [axes_arg(axes), str(keepdims).lower(), "none"],
          lambda: numpy_call(lambda: np.sum(a, axis=axis_kw(axes), keepdims=keepdims)))


@pytest.mark.parametrize("dtype", FLOATS + COMPLEX)
def test_sum_cases(dtype):
    rng = np.random.default_rng(1)
    for shape, axes in CASES:
        a = spread(rng, shape, dtype)
        for keepdims in (False, True):
            check("sum_dtype", [a], [axes_arg(axes), str(keepdims).lower(), "none"],
                  lambda: np.sum(a, axis=axis_kw(axes), keepdims=keepdims))


def test_sum_float64_op():
    # `numeric-cli sum` runs `NDArray.sum` on float64 arrays.
    rng = np.random.default_rng(2)
    for shape, axes in CASES:
        a = spread(rng, shape, np.float64, special=0.01)
        check("sum", [a], [axes_arg(axes), "false"], lambda: np.sum(a, axis=axis_kw(axes)))


def test_sum_negative_zeros():
    # The pairwise sums start from `-0.0`, but NumPy adds them to `0.0`: a sum of `-0.0`s is `0.0`.
    for n in [1, 7, 8, 9, 128, 129, 300]:
        a = np.full(n, -0.0)
        check("sum_dtype", [a], ["none", "false", "none"], lambda: np.sum(a))


CASTS = [(np.float32, np.float64), (np.float64, np.float32), (np.int64, np.float64),
         (np.int32, np.float32), (np.complex64, np.complex128), (np.complex128, np.complex64)]


@pytest.mark.parametrize("src,dst", CASTS)
def test_sum_cast_cases(src, dst):
    # With a cast, NumPy buffers the entries: the runs are summed in pieces of 8192 entries.
    rng = np.random.default_rng(3)
    for shape, axes in CASES + [((24577,), None), ((16385,), None)]:
        a = spread_ints(rng, shape, src) if np.dtype(src).kind == "i" else spread(rng, shape, src)
        check("sum_dtype", [a], [axes_arg(axes), "false", dtype_arg(dst)],
              lambda: numpy_call(lambda: np.sum(a, axis=axis_kw(axes), dtype=dst)))


@given(st.sampled_from(CASTS).flatmap(lambda c: st.tuples(st.just(c[1]), arrays_axes([c[0]]))),
       st.booleans())
def test_sum_cast(case, keepdims):
    dst, (a, axes) = case
    check("sum_dtype", [a], [axes_arg(axes), str(keepdims).lower(), dtype_arg(dst)],
          lambda: numpy_call(lambda: np.sum(a, axis=axis_kw(axes), keepdims=keepdims, dtype=dst)))


# --- mean, var and std ---------------------------------------------------------------------------

@given(arrays_axes(FLOATS + [np.int64]), st.booleans())
def test_mean(a_axes, keepdims):
    a, axes = a_axes
    check("mean", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.mean(a, axis=axis_kw(axes), keepdims=keepdims)))


@pytest.mark.parametrize("op", ["var", "std"])
@given(arrays_axes(FLOATS + [np.int64]), st.sampled_from([0, 1, 2, 0.5]), st.booleans())
def test_var_std(op, a_axes, correction, keepdims):
    a, axes = a_axes
    check(op, [a], [axes_arg(axes), str(correction), str(keepdims).lower()],
          lambda: numpy_call(lambda: getattr(np, op)(a, axis=axis_kw(axes), correction=correction,
                                                     keepdims=keepdims)))


@pytest.mark.parametrize("dtype", FLOATS)
def test_mean_var_cases(dtype):
    rng = np.random.default_rng(4)
    for shape, axes in CASES:
        a = spread(rng, shape, dtype)
        check("mean", [a], [axes_arg(axes), "false"],
              lambda: numpy_call(lambda: np.mean(a, axis=axis_kw(axes))))
        check("var", [a], [axes_arg(axes), "1", "false"],
              lambda: numpy_call(lambda: np.var(a, axis=axis_kw(axes), ddof=1)))
        check("std", [a], [axes_arg(axes), "0", "true"],
              lambda: numpy_call(lambda: np.std(a, axis=axis_kw(axes), keepdims=True)))


# --- trace and nansum ----------------------------------------------------------------------------

@given(st.sampled_from(FLOATS + COMPLEX), st.integers(0, 300), st.integers(0, 300),
       st.integers(-5, 5), st.integers(0, 2 ** 32 - 1))
def test_trace_matrix(dtype, n1, n2, offset, seed):
    # The diagonal of a matrix is summed pairwise, as one run.
    a = spread(np.random.default_rng(seed), (n1, n2), dtype)
    check("trace", [a], [offset, 0, 1, "none"], lambda: np.trace(a, offset=offset))


@given(arrays_axes(FLOATS), st.booleans(), st.integers(0, 2 ** 32 - 1))
def test_nansum(a_axes, keepdims, seed):
    # NumPy replaces the NaNs by `0`, then sums in its order.
    a, axes = a_axes
    a = a.copy()
    a[np.random.default_rng(seed).random(a.shape) < 0.2] = np.nan
    check("nansum", [a], [axes_arg(axes), str(keepdims).lower(), "none"],
          lambda: numpy_call(lambda: np.nansum(a, axis=axis_kw(axes), keepdims=keepdims)))
