"""Statistics, after NumPy's `bench_reduce.py` and `bench_function_base.py`: `mean`, `var`, `std`,
`ptp`, the functions that ignore NaNs (on float64 data with a tenth of NaNs), the order statistics
(median along the last axis of a tall matrix and along the first axis of a wide one, as NumPy's
`Median` benchmark, and of the whole array), `histogram`, `bincount` and `digitize`.

The places of the reductions (`where`) are those of `reductions.py`.
"""

import struct

import numpy as np

from .. import data
from ..core import Case, benchmark
from .reductions import FULL, RSIZES, SCANS, SHORT, STANDARD, axis_arg, place


def float_arg(x):
    """The command-line form of a float64 argument: its bits."""
    return "f:%d" % struct.unpack("<Q", struct.pack("<d", x))[0]


def nan_data(shape, seed=0):
    """Float64 entries in [-1, 1), a tenth of them NaN."""
    return data.with_nans(data.random(shape, "float64", seed))


# --- mean, var, std, ptp --------------------------------------------------------------------------

@benchmark("mean", complexity="n", sizes=RSIZES, name="mean", where=FULL)
def mean_axes(n, where):
    shape, axis = place(n, where)
    a = data.random(shape)
    return Case([a], [axis_arg(axis), "false"], lambda: np.mean(a, axis=axis))


@benchmark("mean", complexity="n", name="mean (dtype grid)", dtype=("float64", "float32", "int64"))
def mean_grid(n, dtype):
    # The data types of `data.GRID` that `mean` takes in numeric-cli.
    a = data.random(n, dtype)
    return Case([a], ["none", "false"], lambda: np.mean(a))


@benchmark("var", complexity="n", sizes=RSIZES, name="var", dtype=("float64", "int64"),
           where=STANDARD)
def var_axes(n, dtype, where):
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "0", "false"], lambda: np.var(a, axis=axis))


@benchmark("std", complexity="n", sizes=RSIZES, name="std", where=SHORT)
def std_axes(n, where):
    shape, axis = place(n, where)
    a = data.random(shape)
    return Case([a], [axis_arg(axis), "1", "false"], lambda: np.std(a, axis=axis, ddof=1))


@benchmark("ptp", complexity="n", sizes=RSIZES, name="ptp", dtype=("float64", "int64"), where=SHORT)
def ptp_axes(n, dtype, where):
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "false"], lambda: np.ptp(a, axis=axis))


# --- the functions that ignore NaNs ---------------------------------------------------------------

def nan_reduction(op, fn, extra, places):
    """Registers the benchmark of the reduction `op`, with the arguments `axes keepdims` followed by
    `extra`, on data with NaNs."""

    @benchmark(op, complexity="n", sizes=RSIZES, name=op, where=places)
    def build(n, where):
        shape, axis = place(n, where)
        a = nan_data(shape)
        return Case([a], [axis_arg(axis), "false", *extra], lambda: fn(a, axis=axis))


# The main functions on four places, their twins (`nanprod` of `nansum`, ...) on three. `nanmean`
# agrees up to rounding only (`close`): it still sums in order, NumPy pairwise (`COVERAGE.md`).
for _op, _fn, _extra, _places in [
        ("nanmean", np.nanmean, [], STANDARD),
        ("nansum", np.nansum, ["none"], STANDARD),
        ("nanprod", np.nanprod, ["none"], SHORT),
        ("nanmax", np.nanmax, [], STANDARD),
        ("nanmin", np.nanmin, [], SHORT),
        ("nanargmax", np.nanargmax, [], STANDARD),
        ("nanargmin", np.nanargmin, [], SHORT)]:
    nan_reduction(_op, _fn, _extra, _places)


@benchmark("nancumsum", complexity="n", sizes=RSIZES, name="nancumsum", where=SCANS)
def nancumsum_axes(n, where):
    shape, axis = place(n, where)
    a = nan_data(shape)
    return Case([a], [axis_arg(axis), "none"], lambda: np.nancumsum(a, axis=axis))


@benchmark("nancumprod", complexity="n", sizes=RSIZES, name="nancumprod",
           where=("square/0", "square/-1", "flat"))
def nancumprod_axes(n, where):
    shape, axis = place(n, where)
    a = nan_data(shape)
    return Case([a], [axis_arg(axis), "none"], lambda: np.nancumprod(a, axis=axis))


# --- order statistics -----------------------------------------------------------------------------

# NumPy's `Median` benchmark: along the last axis of a tall matrix, along the first axis of a wide
# one; and the whole array. Numeric sorts, NumPy partitions.
ORDER_PLACES = ("tall/-1", "wide/0", "all")
QSIZES = (10**3, 10**5, 10**6)


@benchmark("median", complexity="n log n", sizes=QSIZES, name="median",
           dtype=("float64", "int64"), where=ORDER_PLACES)
def median_axes(n, dtype, where):
    shape, axis = place(n, where)
    a = data.random(shape, dtype)
    return Case([a], [axis_arg(axis), "false"], lambda: np.median(a, axis=axis))


@benchmark("nanmedian", complexity="n log n", sizes=QSIZES, name="nanmedian", where=ORDER_PLACES)
def nanmedian_axes(n, where):
    shape, axis = place(n, where)
    a = nan_data(shape)
    return Case([a], [axis_arg(axis), "false"], lambda: np.nanmedian(a, axis=axis))


def quantile_benchmark(op, fn, q, places, nans):
    """Registers the benchmark of `op` at `q`, on data with NaNs if `nans`."""

    @benchmark(op, complexity="n log n", sizes=QSIZES, name=op, where=places)
    def build(n, where):
        shape, axis = place(n, where)
        a = nan_data(shape) if nans else data.random(shape)
        return Case([a], [float_arg(q), axis_arg(axis), "false"], lambda: fn(a, q, axis=axis))


# `percentile` and `nanpercentile` are `quantile` and `nanquantile` at `q / 100`.
quantile_benchmark("quantile", np.quantile, 0.25, ORDER_PLACES, False)
quantile_benchmark("percentile", np.percentile, 90.0, ("all",), False)
quantile_benchmark("nanquantile", np.nanquantile, 0.25, ORDER_PLACES, True)
quantile_benchmark("nanpercentile", np.nanpercentile, 90.0, ("all",), True)


# --- histogram, bincount, digitize ----------------------------------------------------------------

@benchmark("histogram", complexity="n", sizes=QSIZES, name="histogram", bins=(10, 1000),
           weights=(False, True))
def histogram(n, bins, weights):
    # NumPy's `Histogram1D`: the range is that of the entries.
    a = data.random(n)
    w = data.random(n, seed=1, low=0.0, high=1.0)
    inputs = [a, w] if weights else [a]
    return Case(inputs, [str(bins), "none"],
                lambda: np.histogram(a, bins, weights=w if weights else None))


@benchmark("histogram", complexity="n", sizes=QSIZES, name="histogram (range=)",
           dtype=("float64", "int64"))
def histogram_range(n, dtype):
    # A given range that leaves out about half the entries.
    a = data.random(n, dtype)
    lo, hi = (-0.5, 0.5) if dtype == "float64" else (-500.0, 500.0)
    return Case([a], ["100", f"{float_arg(lo)},{float_arg(hi)}"],
                lambda: np.histogram(a, 100, range=(lo, hi)))


@benchmark("bincount", complexity="n", name="bincount", bins=("10", "n"))
def bincount(n, bins):
    # Few bins (most counts in cache) or as many bins as entries.
    a = data.indices(n, 10 if bins == "10" else n)
    return Case([a], ["0"], lambda: np.bincount(a))


@benchmark("bincount_weights", complexity="n", sizes=(10, 10**3, 10**5, 10**6),
           name="bincount (weights)", bins=("10", "n"))
def bincount_weights(n, bins):
    a = data.indices(n, 10 if bins == "10" else n)
    w = data.random(n, seed=1)
    return Case([a, w], ["0"], lambda: np.bincount(a, weights=w))


@benchmark("digitize", complexity="n", sizes=QSIZES, name="digitize",
           edges=("10 increasing", "1000 increasing", "1000 decreasing"))
def digitize(n, edges):
    k, order = edges.split()
    b = np.linspace(-1.0, 1.0, int(k))
    b = b if order == "increasing" else b[::-1].copy()
    a = data.random(n)
    return Case([a, b], ["false"], lambda: np.digitize(a, b))
