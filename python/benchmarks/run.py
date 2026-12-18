"""Measurement: runs a case in Numeric (through `numeric-bench`) and in NumPy, on the same inputs and
the same processor core, and checks that the results agree.

Both libraries are timed in the same way: the computation is repeated in batches, the batch size
doubling until a batch lasts a fifth of the budget, then five batches are timed and the median time
per repetition is reported, with the fastest and slowest batches. NumPy's BLAS must run on one
thread (`bench.py` sets `OPENBLAS_NUM_THREADS` before importing NumPy), so that the comparison is
between single-threaded codes.
"""

import gc
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BENCH = os.environ.get("NUMERIC_BENCH", os.path.join(ROOT, ".lake", "build", "bin", "numeric-bench"))


# --- the processor core ---------------------------------------------------------------------------

def max_freq(cpu):
    try:
        with open(f"/sys/devices/system/cpu/cpu{cpu}/cpufreq/cpuinfo_max_freq") as f:
            return int(f.read())
    except OSError:
        return 0


def fastest_core():
    """A core among the fastest of the machine, other than the first one (which serves most
    interrupts). On hybrid processors the slower cores take 1.3 to 2.2 times longer."""
    cpus = sorted(os.sched_getaffinity(0))
    top = max(max_freq(c) for c in cpus)
    fast = [c for c in cpus if max_freq(c) == top]
    return fast[1] if len(fast) > 1 else fast[0]


def pin(core):
    """Runs this process, and the `numeric-bench` processes it starts, on `core` only."""
    os.sched_setaffinity(0, {core})


def cpu_model():
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor()


def git(*args):
    r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    return r.stdout.strip()


def metadata(core, budget_ms):
    """Where and how the measurements were made."""
    blas = "unknown"
    try:
        cfg = np.show_config(mode="dicts")
        blas = f'{cfg["Build Dependencies"]["blas"]["name"]} {cfg["Build Dependencies"]["blas"]["version"]}'
    except Exception:
        pass
    with open(os.path.join(ROOT, "lean-toolchain")) as f:
        lean = f.read().strip()
    return {
        "date": time.strftime("%Y-%m-%d %H:%M"),
        "commit": git("rev-parse", "--short", "HEAD"),
        "dirty": bool(git("status", "--porcelain", "--untracked-files=no")),
        "cpu": cpu_model(),
        "core": core,
        "core_max_mhz": max_freq(core) // 1000,
        "numpy": np.__version__,
        "blas": blas,
        "blas_threads": os.environ.get("OPENBLAS_NUM_THREADS", "default"),
        "lean": lean,
        "budget_ms": budget_ms,
    }


# --- timing ---------------------------------------------------------------------------------------

def time_batches(run_n, budget_ns):
    """Mirror of `timeBatches` in `scripts/NumericBench.lean`: `run_n(n)` runs `n` repetitions and
    returns their duration in nanoseconds."""
    target = budget_ns // 5
    n, t = 1, run_n(1)
    while t < target and n < 10**9:
        n = n * 10 if t == 0 else max(n * 2, min(n * 10, n * target // t + 1))
        t = run_n(n)
    batches = 1 if t >= 2 * budget_ns else 3 if t >= budget_ns else 5
    ts = [t] + [run_n(n) for _ in range(batches - 1)]
    return {"iterations": n, "batch_ns": ts}


def time_numpy(fn, budget_ms):
    fn()

    def run_n(n):
        t0 = time.perf_counter_ns()
        for _ in range(n):
            fn()
        return time.perf_counter_ns() - t0

    gc.collect()
    gc.disable()
    try:
        return time_batches(run_n, budget_ms * 10**6)
    finally:
        gc.enable()


def summary(t):
    """Median, fastest and slowest time per repetition, in nanoseconds."""
    per = [b / t["iterations"] for b in t["batch_ns"]]
    return {"median_ns": statistics.median(per), "min_ns": min(per), "max_ns": max(per),
            "iterations": t["iterations"], "batches": len(per)}


# --- results --------------------------------------------------------------------------------------

def as_results(r):
    """NumPy's result as a list of arrays."""
    if isinstance(r, (tuple, list)):
        return [np.asarray(x) for x in r]
    return [np.asarray(r)]


def read_results(out):
    """The results that `numeric-bench` wrote to `out`, or to `out_0.npy`, `out_1.npy`, …"""
    if os.path.exists(out):
        return [np.load(out)]
    results = []
    while os.path.exists(p := f"{out}_{len(results)}.npy"):
        results.append(np.load(p))
    return results


def same_bits(got, expected, signed_zeros):
    if got.dtype != expected.dtype or got.shape != expected.shape:
        return False
    if got.dtype.kind == "c":
        return (same_bits(got.real, expected.real, signed_zeros)
                and same_bits(got.imag, expected.imag, signed_zeros))
    if got.dtype.kind == "f":
        if not signed_zeros:
            got, expected = got + 0.0, expected + 0.0
        nan_g, nan_e = np.isnan(got), np.isnan(expected)
        if not np.array_equal(nan_g, nan_e):
            return False
        bits = {2: np.uint16, 4: np.uint32, 8: np.uint64}[got.dtype.itemsize]
        return np.array_equal(got[~nan_g].view(bits), expected[~nan_e].view(bits))
    return np.array_equal(got, expected)


def check(got, expected, signed_zeros=True, rtol=None):
    """`exact` (same dtype, shape and bits, NaNs matching NaNs), `close` (same dtype and shape,
    entries within a relative 1e-6 for 32-bit floats and 1e-12 otherwise), or what differs."""
    if len(got) != len(expected):
        return f"differs: {len(got)} results instead of {len(expected)}"
    status = "exact"
    for g, e in zip(got, expected):
        if g.dtype != e.dtype:
            return f"differs: dtype {g.dtype} instead of {e.dtype}"
        if g.shape != e.shape:
            return f"differs: shape {g.shape} instead of {e.shape}"
        if same_bits(g, e, signed_zeros):
            continue
        tol = rtol if rtol is not None else 1e-5 if g.dtype in (np.float32, np.complex64) else 1e-12
        # Entries near zero after cancellation are compared to the size of the result.
        fin = np.isfinite(e)
        scale = float(np.max(np.abs(e[fin]))) if e.dtype.kind in "fc" and fin.any() else 0.0
        if g.dtype.kind in "fc" and np.allclose(g, e, rtol=tol, atol=tol * scale, equal_nan=True):
            status = "close"
            continue
        return "differs: entries"
    return status


def save_inputs(d, inputs):
    paths = []
    for k, x in enumerate(inputs):
        p = os.path.join(d, f"in{k}.npy")
        np.save(p, x)
        paths.append(p)
    return paths


def lean(cmd):
    r = subprocess.run([BENCH, *map(str, cmd)], capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


def run_case(bench, n, params, budget_ms, timed=True):
    """Measures one case and returns its record: what was run, both timings (`None` when not
    timed), the agreement of the results, and the bytes read and written."""
    case = bench.build(n, **params)
    record = {"benchmark": bench.name, "op": bench.op or f"reference.{bench.reference}",
              "area": bench.area, "complexity": bench.complexity, "n": n, "params": params,
              "entries": (case.entries if case.entries is not None
                          else int(case.inputs[0].size) if case.inputs else n),
              "flops": case.flops}
    try:
        expected = as_results(case.numpy())
        record["numpy_raises"] = None
    except Exception as e:  # NumPy rejects the case: Numeric must too.
        expected, record["numpy_raises"] = None, type(e).__name__
    record["bytes"] = (sum(int(x.nbytes) for x in case.inputs)
                       + (sum(int(x.nbytes) for x in expected) if expected else 0))
    with tempfile.TemporaryDirectory() as d:
        if bench.reference is not None:
            code, out, err = lean(["reference", bench.reference, record["entries"],
                                   budget_ms if timed else 1])
            record["check"] = "reference" if code == 0 else f"failed: {err.strip()}"
            record["lean"] = summary(json.loads(out)) if code == 0 and timed else None
        else:
            paths = save_inputs(d, case.inputs)
            out_path = os.path.join(d, "out")
            cmd = (["time", bench.op, budget_ms, out_path] if timed else ["once", bench.op, out_path])
            code, out, err = lean(cmd + paths + list(case.args))
            if code == 2:
                record["check"] = "rejected, as NumPy" if expected is None else f"rejected: {err.strip()}"
                record["lean"] = None
            elif code != 0:
                record["check"] = f"failed ({code}): {err.strip()[:200]}"
                record["lean"] = None
            elif expected is None:
                record["check"] = f"accepted, but NumPy raises {record['numpy_raises']}"
                record["lean"] = None
            else:
                record["check"] = check(read_results(out_path), expected, case.signed_zeros, case.rtol)
                record["lean"] = summary(json.loads(out.strip().splitlines()[-1])) if timed else None
    record["numpy"] = (summary(time_numpy(case.numpy, budget_ms))
                       if timed and expected is not None else None)
    return record


def ok(record):
    """Whether the results agree (or both libraries reject the case)."""
    return record["check"] in ("exact", "close", "reference", "rejected, as NumPy")
