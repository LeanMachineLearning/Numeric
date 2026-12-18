"""Reference loops: copying, adding and summing `float64` arrays in plain Lean loops over
`FloatArray` (`scripts/NumericBench/Reference.lean`) and in NumPy. They show what Lean's compiled
code reaches on the machine, apart from Numeric's own code."""

import numpy as np

from ..core import Case, benchmark


@benchmark(None, reference="copy", complexity="n", name="reference copy")
def reference_copy(n):
    a = np.arange(n, dtype=np.float64)
    return Case([a], [], lambda: a.copy())


@benchmark(None, reference="add", complexity="n", name="reference add")
def reference_add(n):
    a = np.arange(n, dtype=np.float64)
    return Case([a, a], [], lambda: a + a)


@benchmark(None, reference="sum", complexity="n", name="reference sum")
def reference_sum(n):
    a = np.arange(n, dtype=np.float64)
    return Case([a], [], lambda: a.sum())
