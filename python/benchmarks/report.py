"""Reports on recorded results: the table of timings, the scaling of each benchmark against its
declared complexity, and the comparison of two runs."""

import math

from .core import COMPLEXITIES

# A measured scaling exponent further than this from the declared one is flagged.
SCALING_TOLERANCE = 0.25
# The smallest input on which scaling is fitted: below it, fixed costs dominate.
SCALING_MIN_ENTRIES = 1000


def fmt_time(ns):
    if ns is None:
        return "–"
    for unit, scale in (("s", 1e9), ("ms", 1e6), ("µs", 1e3)):
        if ns >= scale:
            return f"{ns / scale:.3g} {unit}"
    return f"{ns:.3g} ns"


def fmt_params(params):
    return ", ".join(f"{k}={v}" for k, v in params.items())


def ratio(r):
    if r.get("lean") and r.get("numpy"):
        return r["lean"]["median_ns"] / r["numpy"]["median_ns"]
    return None


def gbps(r, side="lean"):
    t = r.get(side)
    return r["bytes"] / t["median_ns"] if t and r.get("bytes") else None


def gflops(r, side="lean"):
    t = r.get(side)
    return r["flops"] / t["median_ns"] if t and r.get("flops") else None


def slope(points):
    """The least-squares slope of `log y` against `log x`."""
    xs = [math.log(x) for x, _ in points]
    ys = [math.log(y) for _, y in points]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    den = sum((x - mx) ** 2 for x in xs)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / den if den else None


def scaling(records):
    """For each benchmark and values of its parameters measured at two sizes or more (from
    `SCALING_MIN_ENTRIES` entries on): the declared exponent, and the exponents measured for Numeric
    and NumPy. `flag` is set when Numeric's exponent is off the declared one."""
    groups = {}
    for r in records:
        if r.get("lean") and r["entries"] >= SCALING_MIN_ENTRIES:
            key = (r["benchmark"], fmt_params(r["params"]))
            groups.setdefault(key, []).append(r)
    rows = []
    for (name, params), rs in sorted(groups.items()):
        if len({r["entries"] for r in rs}) < 2:
            continue
        f = COMPLEXITIES[rs[0]["complexity"]]
        declared = slope([(r["entries"], f(r["entries"])) for r in rs])
        lean_slope = slope([(r["entries"], r["lean"]["median_ns"]) for r in rs])
        np_rs = [r for r in rs if r.get("numpy")]
        np_slope = slope([(r["entries"], r["numpy"]["median_ns"]) for r in np_rs]) if len(np_rs) > 1 else None
        rows.append({"benchmark": name, "params": params, "complexity": rs[0]["complexity"],
                     "declared": declared, "lean": lean_slope, "numpy": np_slope,
                     "flag": lean_slope is not None and abs(lean_slope - declared) > SCALING_TOLERANCE})
    return rows


def table(header, rows, align):
    widths = [max(len(str(c)) for c in col) for col in zip(header, *rows)]
    line = lambda cells: "  ".join(f"{str(c):{a}{w}}" for c, a, w in zip(cells, align, widths))
    return "\n".join([line(header), "  ".join("-" * w for w in widths), *map(line, rows)])


def size_class(entries):
    """The power of ten nearest to `entries`."""
    return 10 ** round(math.log10(max(entries, 1)))


def geomean(xs):
    xs = [x for x in xs if x]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else None


def summary(records):
    """The geometric mean of the Numeric/NumPy ratios, by area and by size class (the power of ten
    nearest to the number of entries), and over each area and each class."""
    areas = sorted({r["area"] for r in records if ratio(r)})
    classes = sorted({size_class(r["entries"]) for r in records if ratio(r)})
    rows = []
    for a in areas + ["all"]:
        rs = [r for r in records if ratio(r) and (a == "all" or r["area"] == a)]
        rows.append([a] + [geomean(ratio(r) for r in rs if size_class(r["entries"]) == c) for c in classes]
                    + [geomean(ratio(r) for r in rs), len(rs)])
    return classes, rows


def text_report(results):
    """The results as plain-text tables."""
    m = results["metadata"]
    out = [f"{m['cpu']}, core {m['core']} ({m['core_max_mhz']} MHz); NumPy {m['numpy']} with "
           f"{m['blas']} on {m['blas_threads']} thread(s); {m['lean']}; commit {m['commit']}"
           f"{' (modified)' if m['dirty'] else ''}; {m['date']}", ""]
    rows = []
    for r in results["records"]:
        q = ratio(r)
        rows.append([r["benchmark"], fmt_params(r["params"]), r["entries"],
                     fmt_time(r["lean"]["median_ns"]) if r.get("lean") else "–",
                     fmt_time(r["numpy"]["median_ns"]) if r.get("numpy") else "–",
                     f"{q:.2f}" if q else "–",
                     f"{gbps(r):.2f}" if gbps(r) else "–", r["check"]])
    out.append(table(["benchmark", "parameters", "entries", "Numeric", "NumPy", "ratio", "GB/s", "check"],
                     rows, "<<>>>>><"))
    classes, srows = summary(results["records"])
    if srows:
        out += ["", "Geometric mean of the ratio Numeric/NumPy, by area and number of entries:", ""]
        out.append(table(["area"] + [f"~{c:.0e}" for c in classes] + ["all", "cases"],
                         [[r[0]] + [f"{x:.2f}" if x else "–" for x in r[1:-1]] + [r[-1]] for r in srows],
                         "<" + ">" * (len(classes) + 2)))
    sc = scaling(results["records"])
    if sc:
        out += ["", "Scaling (exponent of the time in the number of entries):", ""]
        out.append(table(["benchmark", "parameters", "declared", "expected", "Numeric", "NumPy", ""],
                         [[s["benchmark"], s["params"], s["complexity"], f"{s['declared']:.2f}",
                           f"{s['lean']:.2f}", f"{s['numpy']:.2f}" if s["numpy"] else "–",
                           "off" if s["flag"] else ""] for s in sc], "<<<>>><"))
    bad = [r for r in results["records"] if not r["check"].startswith(("exact", "close", "reference", "rejected, as"))]
    if bad:
        out += ["", f"{len(bad)} case(s) where the results disagree:"]
        out += [f"  {r['benchmark']} [{fmt_params(r['params'])}] n={r['n']}: {r['check']}" for r in bad]
    return "\n".join(out)


def compare(base, new, threshold=0.1):
    """Numeric's times in `new` against `base`, case by case: the cases whose median changed by more
    than `threshold` (relatively) and whose ranges of batch times do not overlap."""
    key = lambda r: (r["benchmark"], fmt_params(r["params"]), r["entries"])
    old = {key(r): r for r in base["records"] if r.get("lean")}
    rows, changed = [], 0
    for r in new["records"]:
        o = old.get(key(r))
        if not (o and r.get("lean")):
            continue
        a, b = o["lean"], r["lean"]
        q = b["median_ns"] / a["median_ns"]
        significant = abs(q - 1) > threshold and (b["max_ns"] < a["min_ns"] or b["min_ns"] > a["max_ns"])
        if significant:
            changed += 1
            rows.append([r["benchmark"], fmt_params(r["params"]), r["entries"], fmt_time(a["median_ns"]),
                         fmt_time(b["median_ns"]), f"{q:.2f}", "faster" if q < 1 else "slower"])
    head = (f"{base['metadata']['commit']} → {new['metadata']['commit']}: {changed} case(s) changed by "
            f"more than {threshold:.0%}, beyond the spread of the batches")
    return head + ("\n\n" + table(["benchmark", "parameters", "entries", "before", "after", "ratio", ""],
                                  rows, "<<>>>><") if rows else "")
