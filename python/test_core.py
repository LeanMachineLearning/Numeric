"""Differential tests of the core library: each operation of `numeric-cli` against NumPy."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import axes_arg, check, index_arg
from strategies import (ALL_DTYPES, ANY_FLOAT, INT64, SHAPES, SMALL_INT_FLOAT, arrays, axes_for,
                        numeric_arrays, shape_pairs)


# --- I/O -----------------------------------------------------------------------------------------

@given(st.sampled_from(ALL_DTYPES).flatmap(lambda dt: arrays(dt, SHAPES)), st.booleans())
def test_roundtrip(a, fortran):
    if fortran:
        a = np.asfortranarray(a)
    check("roundtrip", [a], [], lambda: a)


# --- Arithmetic ----------------------------------------------------------------------------------

@st.composite
def binary_inputs(draw, exact=False):
    s, t = draw(shape_pairs())
    dtype = draw(st.sampled_from([np.float64, np.int64]))
    if dtype == np.float64:
        elems = SMALL_INT_FLOAT if exact else ANY_FLOAT
    else:
        elems = st.integers(-1000, 1000) if exact else INT64
    return draw(arrays(dtype, s, elems)), draw(arrays(dtype, t, elems))


@given(binary_inputs(), st.sampled_from(["add", "sub", "mul"]))
def test_arithmetic(ab, op):
    a, b = ab
    fn = {"add": np.add, "sub": np.subtract, "mul": np.multiply}[op]
    with np.errstate(all="ignore"):
        check(op, [a, b], [], lambda: fn(a, b))


@given(SHAPES.flatmap(numeric_arrays))
def test_neg(a):
    with np.errstate(all="ignore"):
        check("neg", [a], [], lambda: np.negative(a))


# --- Reductions ----------------------------------------------------------------------------------

@given(SHAPES.flatmap(lambda s: st.tuples(numeric_arrays(s), axes_for(len(s)))), st.booleans())
def test_sum(a_axes, keepdims):
    # Arbitrary floats, compared bit for bit: `sum` follows NumPy's order (`test_pairwise.py`).
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    check("sum", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: np.sum(a, axis=ax, keepdims=keepdims))


@given(hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=3).flatmap(
    lambda s: st.tuples(st.one_of(arrays(np.float64, s, st.integers(-2, 2).map(float)),
                                  arrays(np.int64, s, st.integers(-2, 2))),
                        axes_for(len(s)))),
       st.booleans())
def test_prod(a_axes, keepdims):
    a, axes = a_axes
    ax = None if axes is None else tuple(axes)
    check("prod", [a], [axes_arg(axes), str(keepdims).lower()],
          lambda: np.prod(a, axis=ax, keepdims=keepdims))


def test_sum_negative_zero():
    a = np.array([[-0.0, -0.0], [-0.0, 0.0]])
    for axes in [None, (0,), (1,), ()]:
        check("sum", [a], [axes_arg(axes), "false"], lambda: np.sum(a, axis=axes))


# --- Linear algebra ------------------------------------------------------------------------------

@st.composite
def matmul_inputs(draw):
    kind = draw(st.sampled_from(["matrix", "batched", "vector", "random"]))
    n = draw(st.integers(0, 4))
    if kind == "matrix":
        s, t = (draw(st.integers(0, 4)), n), (n, draw(st.integers(0, 4)))
    elif kind == "batched":
        bs = draw(hnp.mutually_broadcastable_shapes(num_shapes=2, max_dims=2, max_side=3))
        s = bs.input_shapes[0] + (draw(st.integers(0, 3)), n)
        t = bs.input_shapes[1] + (n, draw(st.integers(0, 3)))
    elif kind == "vector":
        s = (n,) if draw(st.booleans()) else (draw(st.integers(0, 3)), n)
        t = (n,) if draw(st.booleans()) else (n, draw(st.integers(0, 3)))
    else:
        s, t = draw(SHAPES), draw(SHAPES)
    dtype = draw(st.sampled_from([np.float64, np.int64]))
    elems = st.integers(-100, 100).map(float) if dtype == np.float64 else st.integers(-100, 100)
    return draw(arrays(dtype, s, elems)), draw(arrays(dtype, t, elems))


@given(matmul_inputs())
def test_matmul(ab):
    a, b = ab
    check("matmul", [a, b], [], lambda: np.matmul(a, b), signed_zeros=False)


@st.composite
def tensordot_inputs(draw):
    n = draw(st.integers(0, 3))
    cs = draw(hnp.array_shapes(min_dims=n, max_dims=n, min_side=0, max_side=3)) if n else ()
    free1 = draw(hnp.array_shapes(min_dims=0, max_dims=2, min_side=0, max_side=3))
    free2 = draw(hnp.array_shapes(min_dims=0, max_dims=2, min_side=0, max_side=3))
    s, t = free1 + cs, cs + free2
    if draw(st.integers(0, 4)) == 0:
        t = draw(SHAPES)  # possibly mismatched
    dtype = draw(st.sampled_from([np.float64, np.int64]))
    elems = st.integers(-50, 50).map(float) if dtype == np.float64 else st.integers(-50, 50)
    return draw(arrays(dtype, s, elems)), draw(arrays(dtype, t, elems)), n


@given(tensordot_inputs())
def test_tensordot(abn):
    a, b, n = abn
    check("tensordot", [a, b], [str(n)], lambda: np.tensordot(a, b, axes=n), signed_zeros=False)


@st.composite
def vecdot_inputs(draw):
    bs = draw(hnp.mutually_broadcastable_shapes(num_shapes=2, max_dims=3, max_side=3))
    n = draw(st.integers(0, 4))
    s, t = list(bs.input_shapes[0]), list(bs.input_shapes[1])
    # Insert the contracted axis at the same position from the end.
    pos = draw(st.integers(0, min(len(s), len(t))))
    s.insert(len(s) - pos, n)
    t.insert(len(t) - pos, n if draw(st.integers(0, 5)) else n + 1)
    axis = -pos - 1
    dtype = draw(st.sampled_from([np.float64, np.int64, np.complex128, np.complex64]))
    if dtype == np.int64:
        elems = st.integers(-50, 50)
    elif np.dtype(dtype).kind == "c":
        # `vecdot` conjugates its first argument: complex entries check it.
        part = st.integers(-50, 50).map(float)
        elems = st.builds(complex, part, part)
    else:
        elems = st.integers(-50, 50).map(float)
    return draw(arrays(dtype, tuple(s), elems)), draw(arrays(dtype, tuple(t), elems)), axis


@given(vecdot_inputs())
def test_vecdot(abx):
    a, b, axis = abx
    check("vecdot", [a, b], [str(axis)], lambda: np.vecdot(a, b, axis=axis), signed_zeros=False)


# --- Manipulation --------------------------------------------------------------------------------

@st.composite
def reshape_inputs(draw):
    a = draw(SHAPES.flatmap(numeric_arrays))
    if draw(st.booleans()):
        # A valid target shape: a factorization of the size, possibly with one -1.
        dims, rest = [], a.size
        for _ in range(draw(st.integers(0, 3))):
            divisors = [d for d in range(1, 7) if rest % d == 0] if rest else [0, 1, 2]
            d = draw(st.sampled_from(divisors))
            dims.append(d)
            rest = rest // d if d else rest
        dims.append(rest)
        draw(st.randoms()).shuffle(dims)
        if dims and draw(st.booleans()):
            dims[draw(st.integers(0, len(dims) - 1))] = -1
    else:
        dims = draw(st.lists(st.integers(-2, 6), max_size=4))
    return a, dims


@given(reshape_inputs())
def test_reshape(a_dims):
    a, dims = a_dims
    check("reshape", [a], [axes_arg(dims)], lambda: np.reshape(a, dims))


@given(SHAPES.flatmap(lambda s: st.tuples(
    numeric_arrays(s),
    st.one_of(st.permutations(range(len(s))).map(list),
              st.lists(st.integers(-len(s) - 1, len(s)), max_size=len(s) + 1)))))
def test_permute(a_axes):
    a, axes = a_axes
    check("permute", [a], [axes_arg(axes)], lambda: np.permute_dims(a, axes))


@given(SHAPES.flatmap(numeric_arrays))
def test_transpose(a):
    check("transpose", [a], [], lambda: a.T)


@given(SHAPES.flatmap(lambda s: st.tuples(numeric_arrays(s), st.one_of(
    hnp.broadcastable_shapes(s, max_dims=5, max_side=4).map(lambda t: list(t)),
    st.lists(st.integers(-1, 4), max_size=4)))))
def test_broadcast_to(a_shape):
    a, shape = a_shape
    # NumPy's broadcast_to requires target dims >= 0.
    check("broadcast_to", [a], [axes_arg(shape)], lambda: np.broadcast_to(a, shape))


@given(SHAPES.flatmap(lambda s: st.tuples(numeric_arrays(s), st.integers(-len(s) - 2, len(s) + 1))))
def test_expand_dims(a_axis):
    a, axis = a_axis
    check("expand_dims", [a], [str(axis)], lambda: np.expand_dims(a, axis))


# --- Indexing ------------------------------------------------------------------------------------

@st.composite
def index_inputs(draw):
    a = draw(SHAPES.flatmap(numeric_arrays))
    if draw(st.integers(0, 3)) > 0:
        index = draw(hnp.basic_indices(a.shape, min_dims=0, allow_newaxis=True, allow_ellipsis=True))
    else:
        # Arbitrary items: out-of-range integers, zero steps, several ellipses, too many items.
        item = st.one_of(
            st.integers(-6, 6),
            st.builds(slice, st.none() | st.integers(-6, 6), st.none() | st.integers(-6, 6),
                      st.none() | st.integers(-3, 3)),
            st.just(Ellipsis),
            st.none(),
        )
        index = tuple(draw(st.lists(item, max_size=5)))
    return a, index


@given(index_inputs())
def test_index(a_index):
    a, index = a_index
    check("index", [a], [index_arg(index)], lambda: a[index])
