"""Times the operations of `numeric-bench` in Numeric and in NumPy, and prints a table of both.

    lake build numeric-bench && .venv/bin/python python/bench.py [N] [--markdown]

The table is drawn with box characters, or written in Markdown with `--markdown`, as in `PLAN.md`.
"""

import argparse
import os
import subprocess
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


def entries(k):
    """Writes `k` as `10ⁿ` when it is a power of ten."""
    n = len(str(k)) - 1
    return "10" + str(n).translate(str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")) if k == 10**n else str(k)


def table(header, rows, align, markdown=False):
    """Lays out `rows` under `header`, each column as wide as its widest cell.

    `align` gives `"<"` (left) or `">"` (right) for each column. The result is a Markdown table if
    `markdown` holds, and a table drawn with box characters otherwise.
    """
    widths = [max(map(len, col)) for col in zip(header, *rows)]

    def row(cells, edge):
        inner = f" {edge} ".join(f"{c:{a}{w}}" for c, a, w in zip(cells, align, widths))
        return f"{edge} {inner} {edge}"

    if markdown:
        rule = "|" + "|".join(
            "-" * (w + 1) + ":" if a == ">" else ":" + "-" * (w + 1) for a, w in zip(align, widths)
        ) + "|"
        return "\n".join([row(header, "|"), rule, *(row(r, "|") for r in rows)])

    def rule(left, mid, right):
        return left + mid.join("─" * (w + 2) for w in widths) + right

    return "\n".join([
        rule("┌", "┬", "┐"),
        row(header, "│"),
        rule("├", "┼", "┤"),
        *(row(r, "│") for r in rows),
        rule("└", "┴", "┘"),
    ])


def set_rows(m, v):
    """`m[::2] = v` on a copy of `m`, then the sum: Numeric's arrays are values, so `setIndex!`
    copies the buffer of `m`, which is shared, before writing into it."""
    c = m.copy()
    c[::2] = v
    return c.sum()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("n", nargs="?", type=int, default=10**6,
                        help="number of entries of the large arrays (rounded down to a square)")
    parser.add_argument("--markdown", action="store_true", help="print the table in Markdown")
    args = parser.parse_args()
    r = int(args.n**0.5)
    x = np.arange(r * r, dtype=np.float64)
    m = x.reshape(r, r)
    v = np.arange(r, dtype=np.float64)
    mm = np.arange(10000, dtype=np.float64).reshape(100, 100)
    idx = (np.arange(r) * 7919) % r
    # The keys of the searches: `0, …, r * r - 1` in another order, divided by `r`, so in `[0, r)`.
    keys = ((np.arange(r * r) * 7919) % (r * r)) / r
    # `v` in another order, and the permutation that sorts it.
    w = v[idx]
    sorter = np.argsort(w)
    # `0, …, r - 1` in another order, each `r` times, for `unique` and `isin`.
    dup = ((np.arange(r * r) * 7919) % r).astype(np.float64)
    small = np.arange(100, dtype=np.float64)
    a3 = np.arange(10000, dtype=np.float64).reshape(100, 10, 10)
    b3 = np.arange(10000, dtype=np.float64).reshape(10, 10, 100)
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
        "tensordot (axes 2)": lambda: np.tensordot(a3, b3, axes=2).sum(),
        "tensordot (axes [0], [0])": lambda: np.tensordot(mm, mm, axes=([0], [0])).sum(),
        "exp": lambda: np.exp(x).sum(),
        "mean along axis 1": lambda: m.mean(axis=1).sum(),
        "max along axis 0": lambda: m.max(axis=0).sum(),
        "var along axis 0": lambda: m.var(axis=0).sum(),
        "var along axis 1": lambda: m.var(axis=1).sum(),
        "std along axis 1": lambda: m.std(axis=1).sum(),
        "argmax along axis 0": lambda: m.argmax(axis=0).sum(),
        "argmax along axis 1": lambda: m.argmax(axis=1).sum(),
        "cumulative sum along axis 1": lambda: np.cumulative_sum(m, axis=1).sum(),
        "where (matrix > row)": lambda: np.where(m > v, m, v).sum(),
        "flip along axis 0": lambda: np.flip(m, axis=0).copy().sum(),
        "roll along axis 1": lambda: np.roll(m, 3, axis=1).sum(),
        "concat along axis 0": lambda: np.concat([m, m], axis=0).sum(),
        "take 1000 rows": lambda: np.take(m, idx, axis=0).sum(),
        "sort along axis 1": lambda: np.sort(m, axis=1).sum(),
        "searchsorted (keys in a row)": lambda: np.searchsorted(v, keys).sum(),
        "searchsorted with sorter": lambda: np.searchsorted(w, keys, sorter=sorter).sum(),
        "unique_values": lambda: np.unique_values(dup).sum(),
        "unique_counts": lambda: sum(g.sum() for g in np.unique_counts(dup)),
        "unique_inverse": lambda: sum(g.sum() for g in np.unique_inverse(dup)),
        "isin (100 values)": lambda: np.isin(dup, small).sum(),
        "set every other row": lambda: set_rows(m, v),
        "arange (float)": lambda: np.arange(0.0, r * r, 1.0).sum(),
        "linspace": lambda: np.linspace(0.0, 1.0, r * r).sum(),
        "meshgrid (two vectors)": lambda: sum(g.sum() for g in np.meshgrid(v, v)),
        "tril": lambda: np.tril(m).sum(),
        "diff along axis 0": lambda: np.diff(m, axis=0).sum(),
        "diff along axis 1": lambda: np.diff(m, axis=1).sum(),
        "broadcast_arrays (column, row)": lambda: sum(
            g.sum() for g in np.broadcast_arrays(v.reshape(r, 1), v.reshape(1, r))),
    }
    out = subprocess.run([BENCH, str(args.n)], capture_output=True, text=True, check=True).stdout
    rows = []
    for line in out.strip().splitlines():
        label, ms, _ = line.split("\t")
        ms = float(ms)
        np_ms = best(numpy[label])
        rows.append([label, f"{ms:.2f}", f"{np_ms:.2f}", f"{ms / np_ms:.1f}"])
    size = f"{r}×{r} or {entries(r * r)} entries"
    header = ["Operation", "Numeric (ms)", f"NumPy {np.__version__} (ms)", "ratio"]
    if args.markdown:
        header[0] = f"Operation ({size}, float64)"
    else:
        print(f"float64, {size}\n")
    print(table(header, rows, "<>>>", args.markdown))
    print("\nEach operation also sums its result, in both libraries; best of 5 runs.")


if __name__ == "__main__":
    main()
