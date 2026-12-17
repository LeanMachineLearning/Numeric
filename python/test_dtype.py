"""Differential tests of the data types: complex numbers, `.npy` files of every data type, promotion,
casting, arithmetic with promotion, `finfo` and `iinfo`."""

import warnings

import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st

from harness import Rejected, assert_same, check, run_lean
from strategies import COMPLEX_DTYPES, DTYPES, SHAPES, arrays, shape_pairs

NAMES = [np.dtype(dt).name for dt in DTYPES]


# --- .npy files ----------------------------------------------------------------------------------

@given(st.sampled_from(DTYPES).flatmap(lambda dt: arrays(dt, SHAPES)), st.booleans(), st.booleans())
def test_roundtrip(a, fortran, big_endian):
    """Every data type, in C or Fortran order, little- or big-endian. Numeric writes little-endian
    files in C order."""
    if fortran:
        a = np.asfortranarray(a)
    expected = a.copy()
    if big_endian:
        a = a.astype(a.dtype.newbyteorder(">"))
    check("roundtrip", [a], [], lambda: expected)


# --- Promotion -----------------------------------------------------------------------------------

def test_result_type_table():
    """`result_type` for all 13 × 13 pairs of data types."""
    for a in NAMES:
        for b in NAMES:
            assert_same(run_lean("result_type", [], [a, b]), np.zeros((), np.result_type(a, b)))


def test_can_cast_table():
    """Safe casting for all 13 × 13 pairs of data types."""
    for a in NAMES:
        for b in NAMES:
            assert_same(run_lean("can_cast", [], [a, b]), np.array(np.can_cast(a, b, "safe")))


# --- Casting -------------------------------------------------------------------------------------

def in_range_for(a, dst):
    """Replaces by 0 the entries of the real floating-point array `a` whose cast to the integer type
    `dst` C leaves undefined: NaN, infinities, and values whose truncation is out of range."""
    info = np.iinfo(dst)
    out = a.copy()
    flat = out.reshape(-1)
    for k, x in enumerate(flat):
        if not (np.isfinite(x) and info.min <= int(np.trunc(x)) <= info.max):
            flat[k] = 0
    return out


@given(st.sampled_from(DTYPES).flatmap(lambda dt: arrays(dt, SHAPES)), st.sampled_from(DTYPES))
def test_astype(a, dst):
    dst = np.dtype(dst)
    if a.dtype.kind == "c" and dst.kind not in "cb":
        # NumPy discards the imaginary part with a ComplexWarning; the array API forbids the cast.
        with pytest.raises(Rejected):
            run_lean("astype", [a], [dst.name])
        return
    if a.dtype.kind == "f" and dst.kind in "iu":
        a = in_range_for(a, dst)
    with np.errstate(all="ignore"):
        check("astype", [a], [dst.name], lambda: a.astype(dst))


@given(st.sampled_from([np.float32, np.float64]),
       st.sampled_from([np.int8, np.int16, np.int32, np.int64,
                        np.uint8, np.uint16, np.uint32, np.uint64]),
       st.data())
def test_astype_float_to_int_bounds(src, dst, data):
    """Values close to the bounds of the integer type, where truncation matters."""
    info = np.iinfo(dst)
    edges = [info.min, info.max, 0]
    xs = data.draw(st.lists(
        st.sampled_from(edges).flatmap(lambda e: st.floats(e - 2.5, e + 2.5, width=64)),
        max_size=20))
    a = in_range_for(np.array(xs, dtype=src), dst)
    check("astype", [a], [np.dtype(dst).name], lambda: a.astype(dst))


# --- Arithmetic with promotion -------------------------------------------------------------------

OPS = {"add_promote": np.add, "sub_promote": np.subtract, "mul_promote": np.multiply,
       "div_promote": np.divide}


@st.composite
def promote_inputs(draw):
    s, t = draw(shape_pairs())
    da, db = draw(st.sampled_from(DTYPES)), draw(st.sampled_from(DTYPES))
    return draw(arrays(da, s)), draw(arrays(db, t))


@given(promote_inputs(), st.sampled_from(sorted(OPS)))
def test_arithmetic_promote(ab, op):
    a, b = ab
    with np.errstate(all="ignore"), warnings.catch_warnings():
        warnings.simplefilter("ignore")
        check(op, [a, b], [], lambda: OPS[op](a, b))


@given(st.sampled_from(COMPLEX_DTYPES), st.data())
def test_complex_special_values(dt, data):
    """Products and quotients of complex numbers whose parts are zeros, infinities, NaNs, huge or
    tiny numbers: NumPy multiplies with fused multiply-adds and divides with Smith's algorithm."""
    part = st.sampled_from([0.0, -0.0, 1.0, -2.0, 0.5, np.inf, -np.inf, np.nan, 1e300, -1e-300,
                            3e38, 1e-40, 5e-324])
    z = st.builds(complex, part, part)
    with np.errstate(all="ignore"):
        # Some parts overflow to infinity in complex64.
        a = np.array(data.draw(st.lists(z, min_size=1, max_size=30)), dtype=dt)
        b = np.array(data.draw(st.lists(z, min_size=len(a), max_size=len(a))), dtype=dt)
        for op in ["mul_promote", "div_promote", "add_promote", "sub_promote"]:
            check(op, [a, b], [], lambda: OPS[op](a, b))


# --- Complex functions ---------------------------------------------------------------------------

@given(st.sampled_from(COMPLEX_DTYPES).flatmap(lambda dt: arrays(dt, SHAPES)),
       st.sampled_from(["real", "imag", "conj", "complex_abs"]))
def test_complex_unary(a, op):
    fn = {"real": np.real, "imag": np.imag, "conj": np.conj, "complex_abs": np.abs}[op]
    with np.errstate(all="ignore"):
        check(op, [a], [], lambda: fn(a).copy())


# --- finfo and iinfo -----------------------------------------------------------------------------

@pytest.mark.parametrize("name", NAMES)
def test_finfo(name):
    def expected():
        fi = np.finfo(name)
        return np.array([fi.bits, fi.eps, fi.max, fi.min, fi.smallest_normal], dtype=fi.dtype)
    check("finfo", [], [name], expected)


@pytest.mark.parametrize("name", NAMES)
def test_iinfo(name):
    def expected():
        ii = np.iinfo(name)
        return np.array([ii.bits, ii.min, ii.max], dtype=ii.dtype)
    check("iinfo", [], [name], expected)


KINDS = ["bool", "signed integer", "unsigned integer", "integral", "real floating",
         "complex floating", "numeric"]


@given(st.sampled_from(DTYPES), st.lists(st.one_of(st.sampled_from(KINDS), st.sampled_from(DTYPES)),
                                         min_size=1, max_size=3))
def test_isdtype(dt, kinds):
    names = [k if isinstance(k, str) else np.dtype(k).name for k in kinds]
    np_kinds = tuple(k if isinstance(k, str) else np.dtype(k) for k in kinds)
    check("isdtype", [], [np.dtype(dt).name, ";".join(names)],
          lambda: np.array(np.isdtype(np.dtype(dt), np_kinds)))


def test_constants():
    check("constants", [], [], lambda: np.array([np.e, np.inf, np.nan, np.pi]))
