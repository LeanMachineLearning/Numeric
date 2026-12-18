"""Elementwise functions, after NumPy's own benchmarks (`benchmarks/bench_ufunc.py`).

Every function runs on 1-dimensional arrays of `n` entries, of `float64` and, where the function is
meaningful on integers, of an integer type; about ten representative functions run on the whole grid
`data.GRID` of data types (restricted to those they accept): the promoting `add_promote`, `less`,
`maximum`, `abs`, `square`, `sqrt`, `exp`, `where` here, and `mul_promote` and `div_promote` in
`dtypes.py`. A few binary functions also broadcast: a matrix with a row, a column or a
0-dimensional operand, and NumPy's `BroadcastTrailing` (trailing axes of 1, 3, 10 and 100 entries).

The inputs lie in the domain of each function (positive numbers for `log`, `sqrt` and `reciprocal`,
`(-1, 1)` for `arcsin`, `arccos` and `arctanh`, `[1, 10)` for `arccosh`, nonzero divisors, small
exponents and shifts), so that the timings are those of ordinary values. The functions without
promotion (`scripts/NumericCli/Elementwise.lean`, and `add`, `sub`, `mul`, `neg` of
`scripts/NumericCli/Core.lean`) take arrays of a single data type; the `*_promote` functions, casts
and the metadata functions are in `dtypes.py`.

A 0-dimensional operand is always on the right: the first input of a case is its main input, whose
entries the report counts.
"""

import struct

import numpy as np

from .. import data
from ..core import Case, benchmark

# Data types of the functions measured on float64 and an integer type.
REAL = ("float64", "int64")


# --- Inputs ---------------------------------------------------------------------------------------

def scaled(shape, dtype="float64", seed=0, scale=100.0):
    """Random floats in `[-scale, scale)` (for rounding and divisions, where the integer part
    matters, and to compare with integers of `data.random`); `data.random` for other types."""
    if np.dtype(dtype).kind == "f":
        return data.random(shape, dtype, seed, -scale, scale)
    return data.random(shape, dtype, seed)


def divisors(shape, dtype="float64", seed=1):
    """Nonzero divisors: the entries of `data.positive` with random signs (`True` for booleans,
    positive entries for unsigned integers)."""
    dt = np.dtype(dtype)
    if dt.kind == "b":
        return np.ones(shape, dtype=bool)
    p = data.positive(shape, dt, seed)
    if dt.kind == "u":
        return p
    negative = np.random.default_rng(seed + 100).random(shape) < 0.5
    return np.where(negative, -p, p).astype(dt)


def small_ints(shape, dtype, low, high, seed=2):
    """Random integers in `[low, high]`, of data type `dtype`: exponents, shift amounts."""
    return np.random.default_rng(seed).integers(low, high, shape, endpoint=True).astype(dtype)


def with_specials(a, fraction=0.1, seed=1):
    """A copy of the float array `a` with about `fraction` of its entries NaN, `inf` or `-inf`."""
    b = a.copy()
    g = np.random.default_rng(seed)
    mask = g.random(a.shape) < fraction
    b[mask] = g.choice(np.array([np.nan, np.inf, -np.inf], dtype=a.dtype), int(mask.sum()))
    return b


def in_domain(domain, shape, dtype, seed=0):
    """Inputs of a unary function: `any` (`data.random`), `positive`, `unit` (in `(-0.99, 0.99)`)
    or `cosh` (in `[1, 10)`, for `arccosh`). Complex functions are defined everywhere (but at a
    few points): they take `data.random`."""
    if np.dtype(dtype).kind == "c" or domain == "any":
        return data.random(shape, dtype, seed)
    if domain == "positive":
        return data.positive(shape, dtype, seed)
    if domain == "unit":
        return data.random(shape, dtype, seed, -0.99, 0.99)
    if domain == "cosh":
        return data.random(shape, dtype, seed, 1.0, 10.0)
    raise ValueError(domain)


def float_arg(x):
    """The command-line form of a float64 (`f:` and its bits), as in `python/test_quantile.py`."""
    return "f:%d" % struct.unpack("<Q", struct.pack("<d", x))[0]


def unary(op, fn, dtypes, domain="any", name=None, make=None):
    """Registers the benchmark of the unary function `op`, NumPy's `fn`, on 1-dimensional inputs
    of the data types `dtypes`: from `in_domain(domain, …)`, or `make(n, dtype)` if given."""
    def build(n, dtype):
        x = make(n, dtype) if make else in_domain(domain, n, dtype)
        return Case([x], [], lambda: fn(x))
    benchmark(op, complexity="n", name=name or op, dtype=dtypes)(build)


def binary(op, fn, dtypes, make=None, name=None):
    """Registers the benchmark of the binary function `op`, NumPy's `fn`, on two 1-dimensional
    inputs of one of the data types `dtypes`: `make(n, dtype)`, or two `data.random` arrays."""
    def build(n, dtype):
        x, y = make(n, dtype) if make else (data.random(n, dtype, 0), data.random(n, dtype, 1))
        return Case([x, y], [], lambda: fn(x, y))
    benchmark(op, complexity="n", name=name or op, dtype=dtypes)(build)


# --- `add` through each path, `exp` --------------------------------------------------------------

@benchmark("add_promote", complexity="n", name="add_promote (grid)", dtype=data.GRID)
def add(n, dtype):
    x, y = data.random(n, dtype, 0), data.random(n, dtype, 1)
    return Case([x, y], [], lambda: np.add(x, y))


@benchmark("typed.add", complexity="n", name="add (float64, no dispatch)")
def add_typed(n):
    x, y = data.random(n, "float64", 0), data.random(n, "float64", 1)
    return Case([x, y], [], lambda: np.add(x, y))


@benchmark("add", complexity="n", name="add (float64, through numeric-cli)")
def add_cli(n):
    x, y = data.random(n, "float64", 0), data.random(n, "float64", 1)
    return Case([x, y], [], lambda: np.add(x, y))


@benchmark("exp", complexity="n", dtype=("float64", "float32", "complex128"))
def exp(n, dtype):
    x = data.random(n, dtype)
    return Case([x], [], lambda: np.exp(x))


# --- Arithmetic of `numeric-cli`'s core: float64 and int64 only ----------------------------------

@benchmark("add", complexity="n", name="add (int64, through numeric-cli)")
def add_cli_int(n):
    x, y = data.random(n, "int64", 0), data.random(n, "int64", 1)
    return Case([x, y], [], lambda: np.add(x, y))


binary("sub", np.subtract, REAL)
binary("mul", np.multiply, REAL)
unary("neg", np.negative, REAL)


# --- Broadcasting ---------------------------------------------------------------------------------

@benchmark("add", complexity="n", name="add (broadcast)", operand=("row", "column", "0-d"))
def add_broadcast(n, operand):
    """A float64 matrix of about `n` entries plus a row, a column or a 0-dimensional array."""
    r, c = data.shape2(n)
    a = data.random((r, c), seed=0)
    b = {"row": lambda: data.random(c, seed=1), "column": lambda: data.random((r, 1), seed=1),
         "0-d": lambda: np.array(0.5)}[operand]()
    return Case([a, b], [], lambda: np.add(a, b))


@benchmark("add", complexity="n", name="add (broadcast trailing)", trailing=(1, 3, 10, 100))
def add_trailing(n, trailing):
    """NumPy's `BroadcastTrailing`: a float64 matrix of `trailing` columns plus a row, so that the
    inner loop is `trailing` entries long."""
    a = data.random((max(1, n // trailing), trailing), seed=0)
    b = data.random(trailing, seed=1)
    return Case([a, b], [], lambda: np.add(a, b))


@benchmark("less", complexity="n", name="less (0-d operand)")
def less_scalar(n):
    x, s = data.random(n), np.array(0.0)
    return Case([x, s], [], lambda: np.less(x, s))


@benchmark("where", complexity="n", name="where (0-d branch)")
def where_scalar(n):
    c, x, z = data.random(n, "bool", 2), data.random(n), np.array(0.0)
    return Case([c, x, z], [], lambda: np.where(c, x, z))


# --- The grid of data types -----------------------------------------------------------------------

def grid(*exclude):
    return tuple(d for d in data.GRID if d not in exclude)


binary("less", np.less, data.GRID)
binary("maximum", np.maximum, grid("bool"))
unary("abs", np.abs, grid("bool", "complex128"))
unary("square", np.square, grid("bool"))
unary("sqrt", np.sqrt, ("float64", "float32", "complex128"), "positive")


@benchmark("where", complexity="n", dtype=data.GRID)
def where(n, dtype):
    c, x, y = data.random(n, "bool", 2), data.random(n, dtype, 0), data.random(n, dtype, 1)
    return Case([c, x, y], [], lambda: np.where(c, x, y))


# --- Unary functions ------------------------------------------------------------------------------

unary("positive", np.positive, REAL)
unary("sign", np.sign, REAL)
for _op, _fn in {"floor": np.floor, "ceil": np.ceil, "trunc": np.trunc, "round": np.round}.items():
    unary(_op, _fn, ("float64",), make=scaled)
for _op, _fn in {"isnan": np.isnan, "isinf": np.isinf, "isfinite": np.isfinite}.items():
    unary(_op, _fn, ("float64",), make=lambda n, dt: with_specials(data.random(n, dt)))
unary("reciprocal", np.reciprocal, ("float64",), "positive")
unary("signbit", np.signbit, ("float64",))

# Transcendental functions, with their domains (`exp` and `sqrt` are on the grid above); `log` and
# `arctan` also on complex numbers.
TRANSCENDENTAL = {
    "expm1": (np.expm1, "any"), "log": (np.log, "positive"), "log1p": (np.log1p, "positive"),
    "log2": (np.log2, "positive"), "log10": (np.log10, "positive"), "sin": (np.sin, "any"),
    "cos": (np.cos, "any"), "tan": (np.tan, "any"), "arcsin": (np.arcsin, "unit"),
    "arccos": (np.arccos, "unit"), "arctan": (np.arctan, "any"), "sinh": (np.sinh, "any"),
    "cosh": (np.cosh, "any"), "tanh": (np.tanh, "any"), "arcsinh": (np.arcsinh, "any"),
    "arccosh": (np.arccosh, "cosh"), "arctanh": (np.arctanh, "unit"),
}
for _op, (_fn, _domain) in TRANSCENDENTAL.items():
    _dtypes = ("float64", "complex128") if _op in ("log", "arctan") else ("float64",)
    unary(_op, _fn, _dtypes, _domain)

unary("invert", np.invert, ("int64", "bool"))
unary("logical_not", np.logical_not, ("bool",))


# --- Binary functions -----------------------------------------------------------------------------

def dividend_divisor(n, dtype):
    return scaled(n, dtype, 0), divisors(n, dtype, 1)


def base_exponent(n, dtype):
    """Positive float bases with exponents in `[-3, 3)`; integer bases in `[-10, 10]` with
    exponents in `[0, 5]` (NumPy rejects negative integer exponents)."""
    if np.dtype(dtype).kind == "f":
        return data.positive(n, dtype, 0), data.random(n, dtype, 1, -3.0, 3.0)
    return small_ints(n, dtype, -10, 10, 0), small_ints(n, dtype, 0, 5, 1)


def value_shift(n, dtype):
    """Shifts by 0 to 7 bits, within the width of every integer type."""
    return data.random(n, dtype, 0), small_ints(n, dtype, 0, 7, 1)


binary("floor_divide", np.floor_divide, REAL, dividend_divisor)
binary("remainder", np.remainder, REAL, dividend_divisor)
binary("minimum", np.minimum, REAL)
binary("power", np.power, REAL, base_exponent)
binary("divide", np.divide, ("float64",), lambda n, dt: (data.random(n, dt, 0), divisors(n, dt, 1)))
for _op, _fn in {"arctan2": np.arctan2, "hypot": np.hypot, "copysign": np.copysign,
                 "nextafter": np.nextafter, "logaddexp": np.logaddexp}.items():
    binary(_op, _fn, ("float64",))
for _op, _fn in {"equal": np.equal, "not_equal": np.not_equal, "less_equal": np.less_equal,
                 "greater": np.greater, "greater_equal": np.greater_equal}.items():
    binary(_op, _fn, REAL)
for _op, _fn in {"bitwise_and": np.bitwise_and, "bitwise_or": np.bitwise_or,
                 "bitwise_xor": np.bitwise_xor}.items():
    binary(_op, _fn, ("int64", "bool"))
for _op, _fn in {"left_shift": np.left_shift, "right_shift": np.right_shift}.items():
    binary(_op, _fn, ("int64", "int8"), value_shift)
for _op, _fn in {"logical_and": np.logical_and, "logical_or": np.logical_or,
                 "logical_xor": np.logical_xor}.items():
    binary(_op, _fn, ("bool",))


# --- clip, and comparisons of whole arrays --------------------------------------------------------

@benchmark("clip", complexity="n", dtype=REAL, bounds=("0-d", "array"))
def clip(n, dtype, bounds):
    """Bounds below and above zero: 0-dimensional (`np.clip(x, -0.5, 0.5)`), or arrays."""
    x = data.random(n, dtype, 0)
    if bounds == "0-d":
        k = 0.5 if dtype == "float64" else 500
        lo, hi = np.array(-k, dtype), np.array(k, dtype)
    else:
        lo, hi = -np.abs(data.random(n, dtype, 1)), np.abs(data.random(n, dtype, 2))
    return Case([x, lo, hi], [], lambda: np.clip(x, lo, hi))


TOLERANCES = (1e-5, 1e-8)


@benchmark("isclose", complexity="n", dtype=REAL)
def isclose(n, dtype):
    """About half the entries within the default tolerances."""
    a = data.random(n, dtype, 0)
    if dtype == "float64":
        b = a * (1 + data.random(n, dtype, 1, -2e-5, 2e-5))
    else:
        b = a + small_ints(n, dtype, -1, 1, 1)
    rtol, atol = TOLERANCES
    return Case([a, b], [float_arg(rtol), float_arg(atol), "false"],
                lambda: np.isclose(a, b, rtol=rtol, atol=atol))


@benchmark("allclose", complexity="n", dtype=REAL)
def allclose(n, dtype):
    """Every entry close: the whole arrays are compared."""
    a = data.random(n, dtype, 0)
    b = a * (1 + 1e-9) if dtype == "float64" else a.copy()
    rtol, atol = TOLERANCES
    return Case([a, b], [float_arg(rtol), float_arg(atol), "false"],
                lambda: np.allclose(a, b, rtol=rtol, atol=atol))


@benchmark("array_equal", complexity="n", dtype=REAL)
def array_equal(n, dtype):
    """Equal arrays: the whole arrays are compared."""
    a = data.random(n, dtype, 0)
    b = a.copy()
    return Case([a, b], ["false"], lambda: np.array_equal(a, b))


@benchmark("array_equiv", complexity="n", shape=("same", "row"))
def array_equiv(n, shape):
    """Equal float64 arrays of the same shape, or a matrix equal to the broadcast of its row."""
    if shape == "same":
        a = data.random(n, seed=0)
        b = a.copy()
    else:
        r, c = data.shape2(n)
        b = data.random(c, seed=0)
        a = np.tile(b, (r, 1))
    return Case([a, b], [], lambda: np.array_equiv(a, b))
