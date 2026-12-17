"""Differential tests of `Numeric.NDArray.NanStats`: nansum, nanprod, nancumsum, nancumprod, nanmax,
nanmin, nanargmax, nanargmin and ptp, on arrays of every data type with NaNs.

Float sums and products take small integer values with NaNs, so that every partial result is exact:
`nanmean` still adds the numbers one by one, while NumPy sums them pairwise. `nansum` follows
NumPy's order and is tested on arbitrary values in `test_pairwise.py`."""

import numpy as np
from hypothesis import assume, given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check
from strategies import ALL_DTYPES, COMPLEX_DTYPES, arrays, axes_for
from test_keywords import cast_in_range, dtype_arg, numpy_call, target_dtypes

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=4)


def nan_exact_arrays(dtype, shape):
    dt = np.dtype(dtype)
    if dt.kind == "f":
        return hnp.arrays(dt, shape, elements=st.one_of(st.integers(-3, 3).map(float),
                                                         st.just(float("nan"))))
    if dt.kind == "c":
        part = st.one_of(st.integers(-3, 3).map(float), st.just(float("nan")))
        return hnp.arrays(dt, shape, elements=st.builds(complex, part, part))
    return hnp.arrays(dt, shape)


@st.composite
def sum_cases(draw):
    src = draw(st.sampled_from(ALL_DTYPES + COMPLEX_DTYPES))
    a = draw(SMALL_SHAPES.flatmap(lambda s: nan_exact_arrays(src, s)))
    return a, draw(axes_for(a.ndim)), draw(st.booleans()), draw(target_dtypes(src))


def exact_ints(a, dt):
    """Integer entries summed in a float type are kept small, so that every partial sum is exact."""
    if dt is not None and np.dtype(dt).kind in "fc" and a.dtype.kind in "iu":
        return (a % 7).astype(a.dtype)
    return a


def axis_kw(axes):
    return None if axes is None else tuple(axes)


@given(sum_cases(), st.sampled_from(["nansum", "nanprod"]))
def test_nansum(case, op):
    a, axes, keepdims, dt = case
    assume(cast_in_range(a, dt))
    a = exact_ints(a, dt)
    fn = getattr(np, op)
    check(op, [a], [axes_arg(axes), str(keepdims).lower(), dtype_arg(dt)],
          lambda: numpy_call(lambda: fn(a, axis=axis_kw(axes), keepdims=keepdims, dtype=dt)))


@given(sum_cases(), st.sampled_from(["nancumsum", "nancumprod"]), st.integers(-4, 3), st.booleans())
def test_nancumsum(case, op, axis, no_axis):
    a, _, _, dt = case
    assume(cast_in_range(a, dt))
    a = exact_ints(a, dt)
    ax = None if no_axis else axis
    fn = getattr(np, op)
    check(op, [a], ["none" if ax is None else ax, dtype_arg(dt)],
          lambda: numpy_call(lambda: fn(a, axis=ax, dtype=dt)))


@st.composite
def real_cases(draw):
    dt = draw(DTYPES)
    s = draw(SMALL_SHAPES)
    if np.dtype(dt).kind == "f" and draw(st.booleans()):
        a = draw(hnp.arrays(dt, s, elements=st.one_of(st.floats(width=np.dtype(dt).itemsize * 8),
                                                        st.just(float("nan")))))
    else:
        a = draw(arrays(dt, s))
    return a


@given(real_cases(), st.data(), st.sampled_from(["nanmax", "nanmin", "ptp"]), st.booleans())
def test_nanmax(a, data, op, keepdims):
    axes = data.draw(axes_for(a.ndim))
    fn = getattr(np, op)
    check(op, [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: fn(a, axis=axis_kw(axes), keepdims=keepdims)))


@given(real_cases(), st.one_of(st.none(), st.integers(-4, 3)), st.sampled_from(["nanargmax", "nanargmin"]),
       st.booleans())
def test_nanargmax(a, axis, op, keepdims):
    fn = getattr(np, op)
    check(op, [a], ["none" if axis is None else axis, str(keepdims).lower()],
          lambda: numpy_call(lambda: fn(a, axis=axis, keepdims=keepdims)))


@given(sum_cases())
def test_nanmean(case):
    a, axes, keepdims, _ = case
    if a.dtype.kind == "c":
        return
    if a.dtype.kind in "iu":
        # Small values: their float64 sums are exact, so that NumPy's pairwise summation gives the
        # same result as Numeric's left fold, which `nanmean` still uses.
        a = (a % 7).astype(a.dtype)
    check("nanmean", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: numpy_call(lambda: np.nanmean(a, axis=axis_kw(axes), keepdims=keepdims)))
