"""Differential tests of the keyword arguments added to existing functions: `dtype` for `sum`, `prod`,
`cumulative_sum` and `cumulative_prod` (with NumPy's default accumulation types), `tensordot` with
lists of axes, and `searchsorted` with `sorter`.

Integer inputs take any value of their type, so that overflow (which wraps, in NumPy and in
Numeric) is tested. Float inputs take small integer values, which every cast keeps in range (Numeric
saturates the out-of-range casts of floats to integers, NumPy does not), and which keep the results
of `tensordot` exact: NumPy's BLAS does not fix their order. The order of the sums with a `dtype` on
arbitrary values is tested in `test_pairwise.py`.
"""
import warnings

import numpy as np
from hypothesis import assume, given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check
from strategies import ALL_DTYPES, COMPLEX_DTYPES, SHAPES, axes_for

INT_DTYPES = [np.int8, np.int16, np.int32, np.int64, np.uint8, np.uint16, np.uint32, np.uint64]
FLOAT_DTYPES = [np.float32, np.float64]


def exact_arrays(dtype, shape):
    """Arrays whose values keep every sum and product of the tests exact for floats."""
    dt = np.dtype(dtype)
    if dt.kind == "f":
        return hnp.arrays(dt, shape, elements=st.integers(-3, 3).map(float))
    if dt.kind == "c":
        part = st.integers(-3, 3).map(float)
        return hnp.arrays(dt, shape, elements=st.builds(complex, part, part))
    return hnp.arrays(dt, shape)


def dtype_arg(dt):
    return "none" if dt is None else np.dtype(dt).name


def target_dtypes(src):
    """`None` or a target dtype that NumPy and Numeric both accept from `src`: Numeric rejects the
    unsafe casts from complex to real types, which NumPy performs with a warning, and saturates
    out-of-range float-to-integer casts, which the small float values of the tests avoid."""
    kind = np.dtype(src).kind
    targets = [None] + ALL_DTYPES[1:] + COMPLEX_DTYPES
    if kind == "c":
        targets = [None] + COMPLEX_DTYPES
    return st.sampled_from(targets)


@st.composite
def reduction_cases(draw):
    src = draw(st.sampled_from(ALL_DTYPES + COMPLEX_DTYPES))
    a = draw(SHAPES.flatmap(lambda s: exact_arrays(src, s)))
    axes = draw(axes_for(a.ndim))
    keepdims = draw(st.booleans())
    dt = draw(target_dtypes(src))
    return a, axes, keepdims, dt


def cast_in_range(a, dt):
    """Whether NumPy and Numeric agree on casting the entries of `a` to `dt`: Numeric saturates
    out-of-range float-to-integer casts (as its `astype` does), NumPy does not; the only such casts
    in these tests are negative floats to unsigned types."""
    return not (dt is not None and np.dtype(dt).kind == "u" and a.dtype.kind == "f"
                and (a < 0).any())


def exact_ints(a, dt):
    """Integer entries accumulated in a float type are kept small, so that every partial result is
    exact: the products are left folds in both libraries, but the sums of the cumulative functions in
    another type are tested here only on exact values."""
    if dt is not None and np.dtype(dt).kind in "fc" and a.dtype.kind in "iu":
        return (a % 7).astype(a.dtype)
    return a


def numpy_call(fn):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        with np.errstate(all="ignore"):
            return fn()


@given(reduction_cases(), st.sampled_from(["sum", "prod"]))
def test_reduce_dtype(case, op):
    a, axes, keepdims, dt = case
    assume(cast_in_range(a, dt))
    a = exact_ints(a, dt)
    ax = None if axes is None else tuple(axes)
    fn = getattr(np, op)
    check(f"{op}_dtype", [a], [axes_arg(axes), str(keepdims).lower(), dtype_arg(dt)],
          lambda: numpy_call(lambda: fn(a, axis=ax, keepdims=keepdims, dtype=dt)))


@st.composite
def cumulative_cases(draw):
    src = draw(st.sampled_from(ALL_DTYPES + COMPLEX_DTYPES))
    a = draw(SHAPES.flatmap(lambda s: exact_arrays(src, s)))
    axis = draw(st.one_of(st.none(), st.integers(-a.ndim - 1, a.ndim)))
    incl = draw(st.booleans())
    dt = draw(target_dtypes(src))
    return a, axis, incl, dt


@given(cumulative_cases(), st.sampled_from(["cumulative_sum", "cumulative_prod"]))
def test_cumulative_dtype(case, op):
    a, axis, incl, dt = case
    assume(cast_in_range(a, dt))
    a = exact_ints(a, dt)
    fn = getattr(np, op)
    check(f"{op}_dtype", [a], ["none" if axis is None else str(axis), str(incl).lower(),
                               dtype_arg(dt)],
          lambda: numpy_call(lambda: fn(a, axis=axis, include_initial=incl, dtype=dt)))


def test_default_dtype_examples():
    """NumPy's default accumulation types, with overflow in the input type avoided."""
    for src, values in [(np.int8, [127, 127, 127]), (np.uint8, [255, 255]),
                        (np.bool_, [True, True, True]), (np.int32, [2**31 - 1, 2**31 - 1]),
                        (np.uint32, [2**32 - 1, 1])]:
        a = np.array(values, dtype=src)
        check("sum_dtype", [a], ["none", "false", "none"], lambda: np.sum(a))
        check("prod_dtype", [a], ["none", "false", "none"], lambda: np.prod(a))
        check("cumulative_sum_dtype", [a], ["none", "false", "none"],
              lambda: np.cumulative_sum(a))


# --- tensordot with lists of axes -----------------------------------------------------------------

@st.composite
def tensordot_cases(draw):
    dt = draw(st.sampled_from([np.int64, np.float64, np.float32, np.int32]))
    ndim_a = draw(st.integers(0, 4))
    ndim_b = draw(st.integers(0, 4))
    k = draw(st.integers(0, min(ndim_a, ndim_b)))
    axes_a = draw(st.permutations(range(ndim_a)).map(lambda p: list(p[:k])))
    axes_b = draw(st.permutations(range(ndim_b)).map(lambda p: list(p[:k])))
    # Sometimes negative axes, sometimes invalid ones (out of range, repeated, lengths differ).
    axes_a = [x - ndim_a if draw(st.booleans()) else x for x in axes_a]
    if draw(st.integers(0, 9)) == 0:
        axes_a = axes_a + [draw(st.integers(-ndim_a - 1, ndim_a))]
    if draw(st.integers(0, 9)) == 0 and axes_b:
        axes_b = axes_b + [axes_b[0]]
    side = st.integers(1, 3)
    shape_a = [draw(side) for _ in range(ndim_a)]
    shape_b = [draw(side) for _ in range(ndim_b)]
    # Make the paired axes fit, most of the time.
    if draw(st.integers(0, 9)) > 0:
        for xa, xb in zip(axes_a, axes_b):
            if -ndim_a <= xa < ndim_a and -ndim_b <= xb < ndim_b:
                shape_b[xb] = shape_a[xa]
    a = draw(exact_arrays(dt, tuple(shape_a)))
    b = draw(exact_arrays(dt, tuple(shape_b)))
    return a, b, axes_a, axes_b


@given(tensordot_cases())
def test_tensordot_axes(case):
    a, b, axes_a, axes_b = case
    check("tensordot_axes", [a, b], [",".join(map(str, axes_a)), ",".join(map(str, axes_b))],
          lambda: np.tensordot(a, b, axes=(axes_a, axes_b)), signed_zeros=False)


# --- searchsorted with sorter ---------------------------------------------------------------------

@st.composite
def sorter_cases(draw):
    dt = draw(st.sampled_from([np.int64, np.float64, np.int8, np.uint16, np.float32]))
    n = draw(st.integers(0, 8))
    x1 = draw(hnp.arrays(dt, (n,)))
    x2 = draw(SHAPES.flatmap(lambda s: hnp.arrays(dt, s)))
    kind = draw(st.integers(0, 5))
    if kind == 0:
        sorter = draw(hnp.arrays(np.int64, (n,), elements=st.integers(-n - 2, n + 2)))
    elif kind == 1:
        sorter = draw(hnp.arrays(np.int64, (draw(st.integers(0, 9)),),
                                 elements=st.integers(0, max(n - 1, 0))))
    else:
        sorter = np.argsort(x1, kind="stable").astype(
            draw(st.sampled_from([np.int64, np.int32, np.int8, np.uint8, np.uint32])))
    side = draw(st.sampled_from(["left", "right"]))
    return x1, x2, sorter, side


@given(sorter_cases())
def test_searchsorted_sorter(case):
    x1, x2, sorter, side = case
    check("searchsorted_sorter", [x1, x2, sorter], [side],
          lambda: np.searchsorted(x1, x2, side=side, sorter=sorter))
