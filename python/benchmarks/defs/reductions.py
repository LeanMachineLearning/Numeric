"""Reductions along each axis, on square, tall and wide matrices."""

import numpy as np

from .. import data
from ..core import Case, benchmark


@benchmark("sum", complexity="n", dtype=("float64", "int64"), axis=(0, 1, None),
           layout=("square", "tall", "wide"))
def sum(n, dtype, axis, layout):
    a = data.random(data.shape2(n, layout), dtype)
    return Case([a], ["none" if axis is None else str(axis), "false"], lambda: np.sum(a, axis=axis))
