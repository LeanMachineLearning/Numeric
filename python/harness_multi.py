"""Operations of `numeric-cli` with several results, or with a list of input arrays.

An operation with several results writes them to `OUT_0.npy`, `OUT_1.npy`, ... (and nothing else);
`run_lean_multi` reads them back as a list. An operation on a list of arrays takes them as ordinary
inputs, before its other arguments: `run_lean` already passes them that way.
"""

import os
import subprocess
import tempfile

import numpy as np
import pytest

from harness import CLI, Rejected, assert_same


def run_lean_multi(op, inputs, args=()):
    """Runs `numeric-cli op` on the input arrays and returns the list of its results."""
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for k, x in enumerate(inputs):
            p = os.path.join(d, f"in{k}.npy")
            np.save(p, x)
            paths.append(p)
        out = os.path.join(d, "out")
        r = subprocess.run([CLI, op, out, *paths, *map(str, args)], capture_output=True, text=True)
        if r.returncode == 2:
            raise Rejected(r.stderr)
        if r.returncode != 0:
            raise RuntimeError(f"numeric-cli {op} failed ({r.returncode}): {r.stderr}")
        results = []
        while os.path.exists(p := f"{out}_{len(results)}.npy"):
            results.append(np.load(p))
        return results


def check_multi(op, inputs, args, numpy_fn, compare=None):
    """Runs an operation with several results in NumPy and in Numeric. If NumPy raises, Numeric
    must reject the operation; otherwise `compare(got, expected)` must hold, by default the same
    number of results, each the same as by `assert_same`."""
    try:
        expected = [np.asarray(e) for e in numpy_fn()]
    except (ValueError, IndexError, TypeError, np.exceptions.AxisError):
        with pytest.raises(Rejected):
            run_lean_multi(op, inputs, args)
        return
    got = run_lean_multi(op, inputs, args)
    if compare is not None:
        compare(got, expected)
        return
    assert len(got) == len(expected), (len(got), len(expected))
    for g, e in zip(got, expected):
        assert_same(g, e)
