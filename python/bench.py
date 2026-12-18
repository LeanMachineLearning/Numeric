"""Benchmarks of Numeric against NumPy.

    lake build numeric-bench
    .venv/bin/python python/bench.py run [-k FILTER] [--quick] [--out FILE]
    .venv/bin/python python/bench.py report FILE
    .venv/bin/python python/bench.py compare BASE NEW
    .venv/bin/python python/bench.py list
    .venv/bin/python python/bench.py check [-k FILTER]

`run` measures every case of the benchmarks of `python/benchmarks/` (or those whose name or area
contains FILTER) in Numeric and in NumPy, on one of the fastest cores of the machine, with NumPy's
BLAS on one thread, and writes the results to a JSON file (by default
`bench-results/<commit>.json`). `--quick` measures one size per benchmark, the one closest to 10⁵
entries. `report` prints a recorded run; `compare` lists the cases whose Numeric time changed
between two runs. `list` lists the benchmarks; `check` runs every case once at the smallest size,
without timing, and checks the results against NumPy and that every operation has a benchmark.
"""

import argparse
import json
import os
import sys


def parse():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="measure and record")
    r.add_argument("-k", "--filter", default="", help="only benchmarks whose name or area contains this")
    r.add_argument("--quick", action="store_true", help="one size per benchmark, near 10^5 entries")
    r.add_argument("--sizes", default="", help="comma-separated sizes instead of the declared ones")
    r.add_argument("--budget", type=int, default=200, help="milliseconds per measurement and library")
    r.add_argument("--core", type=int, default=None, help="processor core (default: a fastest one)")
    r.add_argument("--blas-threads", default="1", help="threads of NumPy's BLAS (default 1)")
    r.add_argument("--out", default=None, help="the JSON file of the results")
    rep = sub.add_parser("report", help="print a recorded run")
    rep.add_argument("file")
    c = sub.add_parser("compare", help="compare Numeric's times between two runs")
    c.add_argument("base")
    c.add_argument("new")
    c.add_argument("--threshold", type=float, default=0.1)
    sub.add_parser("list", help="list the benchmarks")
    ch = sub.add_parser("check", help="run every case once, check results and coverage")
    ch.add_argument("-k", "--filter", default="")
    return p.parse_args()


def main():
    args = parse()
    # NumPy reads these when it is imported: single-threaded BLAS, as Numeric is single-threaded.
    threads = getattr(args, "blas_threads", "1")
    for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[var] = threads
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from benchmarks import core, report, run

    if args.cmd == "report":
        with open(args.file) as f:
            print(report.text_report(json.load(f)))
        return
    if args.cmd == "compare":
        with open(args.base) as f, open(args.new) as g:
            print(report.compare(json.load(f), json.load(g), args.threshold))
        return

    benches = [b for b in core.load_all()
               if getattr(args, "filter", "") in b.name or getattr(args, "filter", "") in b.area]
    if args.cmd == "list":
        for b in benches:
            n_cases = len(b.sizes) * len(list(b.combinations()))
            print(f"{b.area:14} {b.name:36} {b.op or 'reference.' + b.reference:28} "
                  f"{b.complexity:8} {n_cases} cases")
        print(f"\n{len(benches)} benchmarks")
        return
    if args.cmd == "check":
        sys.exit(check(benches, core, run))

    core_id = args.core if args.core is not None else run.fastest_core()
    run.pin(core_id)
    meta = run.metadata(core_id, args.budget)
    sizes = [int(s) for s in args.sizes.split(",") if s] or None
    records = []
    for b in benches:
        bsizes = sizes or ([min(b.sizes, key=lambda s: abs(s - 10**5))] if args.quick else b.sizes)
        for n, params in b.cases(bsizes):
            r = run.run_case(b, n, params, args.budget)
            records.append(r)
            q = report.ratio(r)
            print(f"{b.name:32} {report.fmt_params(params):40.40} {r['entries']:>10} "
                  f"{report.fmt_time(r['lean']['median_ns']) if r.get('lean') else '–':>10} "
                  f"{report.fmt_time(r['numpy']['median_ns']) if r.get('numpy') else '–':>10} "
                  f"{f'{q:.2f}' if q else '–':>7}  {r['check']}", flush=True)
    results = {"metadata": meta, "records": records}
    out = args.out or os.path.join(run.ROOT, "bench-results",
                                   f"{meta['commit']}{'-modified' if meta['dirty'] else ''}.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        json.dump(results, f, indent=1)
    print(f"\n{len(records)} cases written to {out}")


def check(benches, core, run):
    """Runs every case once at its smallest size; returns 1 if a result disagrees with NumPy or an
    operation has no benchmark."""
    failures = []
    for b in benches:
        for n, params in b.cases([min(b.sizes)]):
            r = run.run_case(b, n, params, 0, timed=False)
            if not run.ok(r):
                failures.append(f"{b.name} {params} n={n}: {r['check']}")
    code, out, _ = run.lean(["list"])
    ops = {line.split("\t")[0] for line in out.splitlines()} - {""}
    missing = sorted(o for o in ops - {b.op for b in core.REGISTRY} - set(core.UNBENCHMARKED)
                     if not o.startswith("npbench."))
    for f in failures:
        print("disagrees:", f)
    if missing:
        print(f"{len(missing)} operation(s) without a benchmark: {' '.join(missing)}")
    print(f"{sum(1 for _ in benches)} benchmarks checked; {len(failures)} disagreement(s)")
    return 1 if failures or missing else 0


if __name__ == "__main__":
    main()
