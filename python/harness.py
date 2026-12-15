"""Run an operation in Numeric (through `numeric-cli`) and in NumPy, and compare the results."""

import os
import subprocess
import tempfile

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CLI = os.environ.get("NUMERIC_CLI", os.path.join(ROOT, ".lake", "build", "bin", "numeric-cli"))


class Rejected(Exception):
    """Numeric rejected the operation, as NumPy does when it raises."""


def run_lean(op, inputs, args=()):
    """Runs `numeric-cli op` on the input arrays and returns its result."""
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for k, x in enumerate(inputs):
            p = os.path.join(d, f"in{k}.npy")
            np.save(p, x)
            paths.append(p)
        out = os.path.join(d, "out.npy")
        r = subprocess.run([CLI, op, out, *paths, *map(str, args)], capture_output=True, text=True)
        if r.returncode == 2:
            raise Rejected(r.stderr)
        if r.returncode != 0:
            raise RuntimeError(f"numeric-cli {op} failed ({r.returncode}): {r.stderr}")
        return np.load(out)


def assert_same(got, expected, signed_zeros=True):
    """Same dtype, shape and entries. Floats are compared bit for bit, except that any NaN matches
    any NaN: this distinguishes -0.0 from 0.0, unless `signed_zeros` is false. Complex numbers are
    compared part by part, in the same way."""
    expected = np.asarray(expected)
    if not signed_zeros and got.dtype.kind == "f":
        got, expected = got + 0.0, expected + 0.0
    assert got.dtype == expected.dtype, (got.dtype, expected.dtype)
    assert got.shape == expected.shape, (got.shape, expected.shape)
    if got.dtype.kind == "c":
        assert_same(got.real, expected.real, signed_zeros)
        assert_same(got.imag, expected.imag, signed_zeros)
    elif got.dtype.kind == "f":
        nan_got, nan_exp = np.isnan(got), np.isnan(expected)
        assert np.array_equal(nan_got, nan_exp), (got, expected)
        bits = {4: np.uint32, 8: np.uint64}[got.dtype.itemsize]
        assert np.array_equal(got[~nan_got].view(bits), expected[~nan_exp].view(bits)), (got, expected)
    else:
        assert np.array_equal(got, expected), (got, expected)


def check(op, inputs, args, numpy_fn, signed_zeros=True):
    """Runs the operation in NumPy and in Numeric. If NumPy raises, Numeric must reject the
    operation; otherwise both results must be the same. With `signed_zeros=False`, zeros are compared
    up to sign: NumPy's sums of products (BLAS) do not fix the sign of a zero result."""
    try:
        expected = numpy_fn()
    except (ValueError, IndexError, TypeError, np.exceptions.AxisError):
        with pytest.raises(Rejected):
            run_lean(op, inputs, args)
        return
    assert_same(run_lean(op, inputs, args), expected, signed_zeros)


def axes_arg(axes):
    """The command-line form of an axis argument."""
    if axes is None:
        return "none"
    return ",".join(map(str, axes))


def index_arg(index):
    """The command-line form of a basic index."""
    if not isinstance(index, tuple):
        index = (index,)

    def item(it):
        if it is Ellipsis:
            return "..."
        if it is None:
            return "None"
        if isinstance(it, slice):
            parts = ["" if p is None else str(p) for p in (it.start, it.stop, it.step)]
            return ":".join(parts)
        return str(int(it))

    return ",".join(item(it) for it in index)
