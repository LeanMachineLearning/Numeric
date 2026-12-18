"""Sorting, searching and set functions, after NumPy's own benchmarks: `bench_function_base.Sort`
(the data orders of `data.ORDERS` on several data types), `bench_searchsorted` (sorted and random
keys, few and many, with and without `sorter`) and `bench_lib` (`unique` with few and many distinct
values, `isin` against few and many test values).

The operations that sort take `n log n`, and so do the set functions (they sort) and the searches of
`n` keys. Sizes stop at 10⁶ entries for them, where one sort in Numeric takes a fraction of a second
(10⁷ entries take seconds). `float64` arrays are stored unboxed and `int64` ones as arrays of boxed
values, so both are measured.
"""

import numpy as np

from .. import data
from ..core import Case, benchmark

# The sizes of the operations that sort, and of `trim_zeros` (0.1 µs per entry in Numeric): at 10⁷
# entries, one run of Numeric takes a second or more.
SIZES_TO_1E6 = (10, 10**3, 10**5, 10**6)
# The sizes of the operations that Numeric computes in quadratic time (`lexsort`, `isin` against `n`
# test values): 10⁴ entries take a tenth of a second, 10⁵ entries several seconds.
QUADRATIC_SIZES = (10, 10**3, 10**4)
# The number of distinct values of the inputs of the set functions: few, or about `n` (`n` draws
# among `n` values give `0.63 n` distinct ones).
DISTINCT = (100, "n")

# --- sort, argsort, lexsort -----------------------------------------------------------------------


@benchmark("sort", complexity="n log n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           order=data.ORDERS)
def sort(n, dtype, order):
    a = data.ordered(n, dtype, order)
    return Case([a], ["-1", "false", "true"], lambda: np.sort(a, kind="stable"))


@benchmark("sort", complexity="n log n", sizes=SIZES_TO_1E6, name="sort (narrow types)",
           dtype=("int8", "bool"), order=("random", "sorted"))
def sort_narrow(n, dtype, order):
    a = data.ordered(n, dtype, order)
    return Case([a], ["-1", "false", "true"], lambda: np.sort(a, kind="stable"))


@benchmark("sort", complexity="n log n", sizes=SIZES_TO_1E6, name="sort (rows of a square matrix)",
           dtype=("float64", "int64"), order=("random", "sorted", "reversed"))
def sort_rows(n, dtype, order):
    """The rows of a square matrix, each in the given order (the entries in row-major order are)."""
    r = data.side(n)
    a = data.ordered(r * r, dtype, order).reshape(r, r)
    return Case([a], ["-1", "false", "true"], lambda: np.sort(a, axis=-1, kind="stable"))


@benchmark("argsort", complexity="n log n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           order=data.ORDERS)
def argsort(n, dtype, order):
    a = data.ordered(n, dtype, order)
    return Case([a], ["-1", "false", "true"], lambda: np.argsort(a, kind="stable"))


@benchmark("argsort", complexity="n log n", sizes=SIZES_TO_1E6,
           name="argsort (rows of a square matrix)", order=("random", "sorted"))
def argsort_rows(n, order):
    r = data.side(n)
    a = data.ordered(r * r, "float64", order).reshape(r, r)
    return Case([a], ["-1", "false", "true"], lambda: np.argsort(a, axis=-1, kind="stable"))


@benchmark("lexsort", complexity="n log n", sizes=QUADRATIC_SIZES, keys=(1, 2),
           dtype=("float64", "int64"))
def lexsort(n, keys, dtype):
    """One random key, or a second key of 10 distinct values that decides first (NumPy's last key),
    so that the first one breaks its ties.

    `lexsort` takes any number of keys, so `numeric-bench` passes their files as arguments and
    Numeric reads them in each repetition: its time includes reading the keys (about 0.1 µs per
    entry and key here, measured through `ix_`), which NumPy's does not. Numeric's `lexsort` is
    quadratic today, which makes the reading negligible; the declared complexity is that of a sort,
    so the report flags it."""
    ks = [data.random(n, dtype, seed=0)]
    if keys == 2:
        ks.append(data.few_values(n, 10, dtype, seed=1))
    return Case(ks, [], lambda: np.lexsort(tuple(ks)))


# --- searchsorted ---------------------------------------------------------------------------------

def search_inputs(n, m, dtype, keys, seed=1):
    """A sorted array of `n` entries, and `m` keys over its range and a tenth beyond, in random
    order or sorted. For integers, after NumPy's `bench_searchsorted`, the array is `arange(n)`."""
    g = np.random.default_rng(seed)
    if np.dtype(dtype).kind == "f":
        x1 = np.sort(data.random(n, dtype))
        x2 = g.uniform(-1.1, 1.1, m).astype(dtype)
    else:
        x1 = np.arange(n, dtype=dtype)
        x2 = g.integers(-(n // 10) - 1, n + n // 10 + 1, m, dtype=dtype)
    if keys == "sorted":
        x2 = np.sort(x2)
    return x1, x2


@benchmark("searchsorted", complexity="n log n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           keys=("random", "sorted"))
def searchsorted(n, dtype, keys):
    """`n` keys in a sorted array of `n` entries."""
    x1, x2 = search_inputs(n, n, dtype, keys)
    return Case([x1, x2], ["left"], lambda: np.searchsorted(x1, x2, side="left"))


@benchmark("searchsorted", complexity="1", sizes=SIZES_TO_1E6, name="searchsorted (100 keys)",
           dtype=("float64", "int64"), keys=("random", "sorted"))
def searchsorted_few(n, dtype, keys):
    """100 keys in a sorted array of `n` entries: `100 log n` comparisons, nearly constant."""
    x1, x2 = search_inputs(n, 100, dtype, keys)
    return Case([x1, x2], ["right"], lambda: np.searchsorted(x1, x2, side="right"))


@benchmark("searchsorted_sorter", complexity="n log n", sizes=SIZES_TO_1E6,
           dtype=("float64", "int64"), keys=("random", "sorted"))
def searchsorted_sorter(n, dtype, keys):
    """`n` keys in an array of `n` entries in random order, through the permutation sorting it."""
    x1, x2 = search_inputs(n, n, dtype, keys)
    x1 = np.random.default_rng(2).permutation(x1)
    sorter = np.argsort(x1, kind="stable").astype(np.int64)
    return Case([x1, x2, sorter], ["left"],
                lambda: np.searchsorted(x1, x2, side="left", sorter=sorter))


# --- set functions --------------------------------------------------------------------------------

def set_input(n, dtype, distinct):
    return data.few_values(n, n if distinct == "n" else distinct, dtype)


@benchmark("unique_values", complexity="n log n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           distinct=DISTINCT)
def unique_values(n, dtype, distinct):
    """NumPy's `unique_values` returns its values in no specified order (a hash table for integers);
    Numeric sorts them, as NumPy's `unique` does."""
    a = set_input(n, dtype, distinct)
    return Case([a], [], lambda: np.unique(a))


@benchmark("unique_counts", complexity="n log n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           distinct=DISTINCT)
def unique_counts(n, dtype, distinct):
    a = set_input(n, dtype, distinct)
    return Case([a], [], lambda: np.unique_counts(a))


@benchmark("unique_inverse", complexity="n log n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           distinct=DISTINCT)
def unique_inverse(n, dtype, distinct):
    a = set_input(n, dtype, distinct)
    return Case([a], [], lambda: np.unique_inverse(a))


@benchmark("unique_all", complexity="n log n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           distinct=DISTINCT)
def unique_all(n, dtype, distinct):
    a = set_input(n, dtype, distinct)
    return Case([a], [], lambda: np.unique_all(a))


@benchmark("isin", complexity="n", dtype=("float64", "int64"))
def isin(n, dtype):
    """`n` entries against 10 test values; about half of the entries are among them."""
    x1 = data.few_values(n, 20, dtype, seed=0)
    x2 = data.few_values(10, 20, dtype, seed=1)
    return Case([x1, x2], ["false"], lambda: np.isin(x1, x2))


@benchmark("isin", complexity="n log n", sizes=QUADRATIC_SIZES, name="isin (n test values)",
           dtype=("float64", "int64"))
def isin_many(n, dtype):
    """`n` entries against `n` test values, both drawn among `2 n` values, after NumPy's
    `bench_lib.Isin`: about 40% of the entries are found. NumPy sorts; Numeric compares each entry
    with the test values until it finds it, a quadratic time, which the report flags against the
    declared complexity of a sort."""
    x1 = data.few_values(n, 2 * n, dtype, seed=0)
    x2 = data.few_values(n, 2 * n, dtype, seed=1)
    return Case([x1, x2], ["false"], lambda: np.isin(x1, x2))


# --- trim_zeros -----------------------------------------------------------------------------------

@benchmark("trim_zeros", complexity="n", sizes=SIZES_TO_1E6, dtype=("float64", "int64"),
           trim=("fb", "f", "b"))
def trim_zeros(n, dtype, trim):
    """A tenth of the entries are zeros at each end, the others nonzero. NumPy returns a view of the
    trimmed array; Numeric's arrays have no strides and copy it, so NumPy's copies it too."""
    a = data.positive(n, dtype)
    z = n // 10
    a[:z] = 0
    a[n - z:] = 0
    return Case([a], [trim], lambda: np.array(np.trim_zeros(a, trim)))
