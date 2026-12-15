"""Times the operations of `numeric-bench` in Numeric and in NumPy, and prints a Markdown table.

    lake build numeric-bench && .venv/bin/python python/bench.py [N]
"""

import os
import subprocess
import sys
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BENCH = os.environ.get("NUMERIC_BENCH", os.path.join(ROOT, ".lake", "build", "bin", "numeric-bench"))


def best(f, reps=5):
    f()
    times = []
    for _ in range(reps):
        t0 = time.perf_counter()
        f()
        times.append(time.perf_counter() - t0)
    return min(times) * 1e3


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
    r = int(n**0.5)
    x = np.arange(r * r, dtype=np.float64)
    m = x.reshape(r, r)
    v = np.arange(r, dtype=np.float64)
    mm = np.arange(10000, dtype=np.float64).reshape(100, 100)
    idx = (np.arange(r) * 7919) % r
    numpy = {
        "elementwise add": lambda: (x + x).sum(),
        "multiply by a scalar": lambda: (x * 2).sum(),
        "broadcast add (matrix + row)": lambda: (m + v).sum(),
        "transpose (copy)": lambda: np.ascontiguousarray(m.T).sum(),
        "sum along axis 0": lambda: m.sum(axis=0).sum(),
        "sum along axis 1": lambda: m.sum(axis=1).sum(),
        "sum of all entries": lambda: m.sum(),
        "slice [::2] (copy)": lambda: m[::2].copy().sum(),
        "matmul 100x100": lambda: (mm @ mm).sum(),
        "exp": lambda: np.exp(x).sum(),
        "mean along axis 1": lambda: m.mean(axis=1).sum(),
        "max along axis 0": lambda: m.max(axis=0).sum(),
        "cumulative sum along axis 1": lambda: np.cumulative_sum(m, axis=1).sum(),
        "where (matrix > row)": lambda: np.where(m > v, m, v).sum(),
        "flip along axis 0": lambda: np.flip(m, axis=0).copy().sum(),
        "roll along axis 1": lambda: np.roll(m, 3, axis=1).sum(),
        "concat along axis 0": lambda: np.concat([m, m], axis=0).sum(),
        "take 1000 rows": lambda: np.take(m, idx, axis=0).sum(),
        "sort along axis 1": lambda: np.sort(m, axis=1).sum(),
    }
    out = subprocess.run([BENCH, str(n)], capture_output=True, text=True, check=True).stdout
    print(f"| Operation ({r}×{r} or {r * r} entries, float64) | Numeric (ms) | NumPy {np.__version__} (ms) | ratio |")
    print("|---|---|---|---|")
    for line in out.strip().splitlines():
        label, ms, _ = line.split("\t")
        ms = float(ms)
        np_ms = best(numpy[label])
        print(f"| {label} | {ms:.2f} | {np_ms:.2f} | {ms / np_ms:.1f} |")
    print("\nEach operation also sums its result, in both libraries; best of 5 runs.")


if __name__ == "__main__":
    main()
