"""Sorting and searching, on the data orders of NumPy's own benchmarks."""

import numpy as np

from .. import data
from ..core import Case, benchmark


@benchmark("sort", complexity="n log n", dtype=("float64", "int64"), order=data.ORDERS)
def sort(n, dtype, order):
    a = data.ordered(n, dtype, order)
    return Case([a], ["-1", "false", "true"], lambda: np.sort(a, kind="stable"))
