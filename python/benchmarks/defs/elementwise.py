"""Elementwise functions, on the data types of NumPy's own grid."""

import numpy as np

from .. import data
from ..core import Case, benchmark


@benchmark("add_promote", complexity="n", dtype=data.GRID)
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
