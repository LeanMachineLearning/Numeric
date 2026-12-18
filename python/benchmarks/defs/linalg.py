"""Products of arrays."""

import numpy as np

from .. import data
from ..core import Case, benchmark


@benchmark("matmul", complexity="n^1.5", sizes=(10**2, 10**4, 10**6))
def matmul(n):
    r = data.side(n)
    a, b = data.random((r, r), seed=0), data.random((r, r), seed=1)
    return Case([a, b], [], lambda: a @ b, flops=2.0 * r**3, signed_zeros=False)
