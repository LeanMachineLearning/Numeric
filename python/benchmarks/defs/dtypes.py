"""Data types: the binary functions with type promotion (`*_promote`, NumPy's functions on arrays of
different data types), casts, the metadata functions (`result_type`, `can_cast`, `isdtype`,
`finfo`, `iinfo`, the constants) and the parts of complex numbers (`scripts/NumericCli/DType.lean`).

The promoting functions run on pairs of different data types, the common case of promotion (a
float64 array with an int64 one, an int8 array with an int64 one, …), on 1-dimensional arrays of
`n` entries; `mul_promote` and `div_promote` also run on the whole grid `data.GRID` (with
`add_promote`, in `elementwise.py`), and `mul_promote` with a 0-dimensional operand. Inputs are
chosen as in `elementwise.py`: nonzero divisors, small exponents and shifts.

The metadata functions take no array: they are measured once (`sizes=(1,)`), in constant time.
"""

import numpy as np

from .. import data
from ..core import Case, benchmark
from .elementwise import divisors, scaled, small_ints

# Pairs of data types, written `a,b`.
ARITH = ("float64,int64", "int8,int64")
FLOAT = ("float32,float64", "int64,float64")
BITS = ("int8,int64", "bool,int8")
SHIFT = ("int8,int64", "int64,int64")
LOGICAL = ("bool,bool", "float64,int64")


def pair(dtypes):
    return dtypes.split(",")


def any_values(n, da, db):
    """Random entries; floats in `[-1000, 1000)`, the range of the integers of `data.random`, so
    that comparisons with integers go both ways."""
    return scaled(n, da, 0, 1000.0), scaled(n, db, 1, 1000.0)


def dividend_divisor(n, da, db):
    return scaled(n, da, 0), divisors(n, db, 1)


def base_exponent(n, da, db):
    """Positive float bases or integer bases in `[-5, 5]`; float exponents in `[-3, 3)` or integer
    exponents in `[0, 4]` (NumPy rejects negative integer exponents of integers)."""
    x = data.positive(n, da, 0) if np.dtype(da).kind == "f" else small_ints(n, da, -5, 5, 0)
    y = data.random(n, db, 1, -3.0, 3.0) if np.dtype(db).kind == "f" else small_ints(n, db, 0, 4, 1)
    return x, y


def value_shift(n, da, db):
    return data.random(n, da, 0), small_ints(n, db, 0, 7, 1)


def random_pair(n, da, db):
    return data.random(n, da, 0), data.random(n, db, 1)


def promoting(op, fn, pairs, make=random_pair, name=None):
    """Registers the benchmark of the promoting function `op`, NumPy's `fn`, on two 1-dimensional
    inputs `make(n, a, b)` for each pair `a,b` of data types of `pairs`."""
    def build(n, dtypes):
        x, y = make(n, *pair(dtypes))
        return Case([x, y], [], lambda: fn(x, y))
    benchmark(op, complexity="n", name=name or op, dtypes=pairs)(build)


# --- Promotion ------------------------------------------------------------------------------------

@benchmark("mul_promote", complexity="n", name="mul_promote (grid)", dtype=data.GRID)
def mul_grid(n, dtype):
    x, y = data.random(n, dtype, 0), data.random(n, dtype, 1)
    return Case([x, y], [], lambda: np.multiply(x, y))


@benchmark("div_promote", complexity="n", name="div_promote (grid)", dtype=data.GRID)
def div_grid(n, dtype):
    """True division: booleans and integers are divided as float64s."""
    x, y = data.random(n, dtype, 0), divisors(n, dtype, 1)
    return Case([x, y], [], lambda: np.divide(x, y))


promoting("add_promote", np.add, ("float64,int64", "float32,float64", "int8,int64",
                                  "int64,float32", "bool,float64", "complex128,float64"),
          name="add_promote (mixed)")
promoting("sub_promote", np.subtract, ARITH)
promoting("mul_promote", np.multiply, ARITH)
promoting("div_promote", np.divide, ARITH, dividend_divisor)
promoting("floor_divide_promote", np.floor_divide, ARITH, dividend_divisor)
promoting("remainder_promote", np.remainder, ARITH, dividend_divisor)
promoting("power_promote", np.power, ARITH, base_exponent)
promoting("maximum_promote", np.maximum, ARITH, any_values)
promoting("minimum_promote", np.minimum, ARITH, any_values)
for _op, _fn in {"arctan2": np.arctan2, "hypot": np.hypot, "copysign": np.copysign,
                 "nextafter": np.nextafter, "logaddexp": np.logaddexp}.items():
    promoting(f"{_op}_promote", _fn, FLOAT)
# The comparisons share their loop: two of them on both pairs, the others on the first.
for _op, _fn in {"equal": np.equal, "not_equal": np.not_equal, "less": np.less,
                 "less_equal": np.less_equal, "greater": np.greater,
                 "greater_equal": np.greater_equal}.items():
    promoting(f"{_op}_promote", _fn, ARITH if _op in ("equal", "less") else ARITH[:1], any_values)
for _op, _fn in {"bitwise_and": np.bitwise_and, "bitwise_or": np.bitwise_or,
                 "bitwise_xor": np.bitwise_xor}.items():
    promoting(f"{_op}_promote", _fn, BITS)
for _op, _fn in {"left_shift": np.left_shift, "right_shift": np.right_shift}.items():
    promoting(f"{_op}_promote", _fn, SHIFT, value_shift)
for _op, _fn in {"logical_and": np.logical_and, "logical_or": np.logical_or,
                 "logical_xor": np.logical_xor}.items():
    promoting(f"{_op}_promote", _fn, LOGICAL)


@benchmark("mul_promote", complexity="n", name="mul_promote (0-d operand)",
           dtypes=("float64,float64", "float32,float64", "int8,int64"))
def mul_scalar(n, dtypes):
    """An array times a 0-dimensional array, which promotes as an array (NEP 50: only Python
    scalars are weakly typed): float32 times a float64 gives float64."""
    da, db = pair(dtypes)
    x, s = data.random(n, da, 0), np.array(3, db)
    return Case([x, s], [], lambda: np.multiply(x, s))


# --- Casts ----------------------------------------------------------------------------------------

def cast(name, casts):
    def build(n, cast):
        src, dst = cast.split("->")
        # Floats in `[-1000, 1000)`, cast to integers without overflow.
        x = scaled(n, src, 0, 1000.0)
        return Case([x], [dst], lambda: x.astype(dst))
    benchmark("astype", complexity="n", name=name, cast=casts)(build)


cast("astype (widening)", ("float32->float64", "int8->int64", "int64->float64", "bool->float64"))
cast("astype (narrowing)", ("float64->float32", "float64->int64", "int64->int8",
                            "complex128->complex64"))


# --- Metadata -------------------------------------------------------------------------------------

PAIRS = ("int8,uint64", "float32,int64", "complex64,float64", "bool,int8")


@benchmark("result_type", complexity="1", sizes=(1,), dtypes=PAIRS)
def result_type(n, dtypes):
    """Written as the zero of the promoted type, whose data type is the answer."""
    a, b = pair(dtypes)
    return Case([], [a, b], lambda: np.zeros((), np.result_type(a, b)))


@benchmark("can_cast", complexity="1", sizes=(1,), dtypes=PAIRS)
def can_cast(n, dtypes):
    a, b = pair(dtypes)
    return Case([], [a, b], lambda: np.array(np.can_cast(a, b, "safe")))


@benchmark("isdtype", complexity="1", sizes=(1,),
           query=("float64:real floating", "int8:integral;bool", "complex128:numeric"))
def isdtype(n, query):
    dt, kinds = query.split(":")
    np_kinds = tuple(kinds.split(";"))
    return Case([], [dt, kinds], lambda: np.array(np.isdtype(np.dtype(dt), np_kinds)))


@benchmark("constants", complexity="1", sizes=(1,))
def constants(n):
    return Case([], [], lambda: np.array([np.e, np.inf, np.nan, np.pi]))


@benchmark("finfo", complexity="1", sizes=(1,), dtype=("float64", "float32", "complex128"))
def finfo(n, dtype):
    def expected():
        fi = np.finfo(dtype)
        return np.array([fi.bits, fi.eps, fi.max, fi.min, fi.smallest_normal], dtype=fi.dtype)
    return Case([], [dtype], expected)


@benchmark("iinfo", complexity="1", sizes=(1,), dtype=("int64", "int8", "uint8"))
def iinfo(n, dtype):
    def expected():
        ii = np.iinfo(dtype)
        return np.array([ii.bits, ii.min, ii.max], dtype=ii.dtype)
    return Case([], [dtype], expected)


# --- Complex numbers ------------------------------------------------------------------------------

def complex_part(op, fn, dtypes):
    def build(n, dtype):
        z = data.random(n, dtype)
        return Case([z], [], lambda: fn(z))
    benchmark(op, complexity="n", name=op, dtype=dtypes)(build)


# NumPy's `real` and `imag` are views; Numeric's are new arrays, so NumPy's copies them too.
complex_part("real", lambda z: np.real(z).copy(), ("complex128",))
complex_part("imag", lambda z: np.imag(z).copy(), ("complex128",))
complex_part("conj", np.conj, ("complex128",))
complex_part("complex_abs", np.abs, ("complex128", "complex64"))
