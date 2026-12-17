import Numeric

/-!
# `numeric-bench`

Times common operations on `float64` arrays. `python/bench.py` runs the same operations in NumPy and
prints both timings side by side.

```
numeric-bench N
```

`N` is the number of entries of the large arrays (a square number).
-/

open Numeric

/-- The 1-dimensional array `0, 1, …, n - 1`. -/
def iota (n : Nat) : NDArray Float := NDArray.ofFn [n] fun i _ => (i.headD 0).toFloat

/-- Runs `k` `reps` times and prints the best time, in milliseconds, after its label. -/
def time (label : String) (reps : Nat) (k : Unit → Float) : IO Unit := do
  let mut best : Nat := 0
  let mut check : Float := 0
  for r in [0:reps] do
    let t0 ← IO.monoNanosNow
    let v := k ()
    -- Force the result before stopping the clock.
    if v.isNaN then IO.print ""
    let t1 ← IO.monoNanosNow
    check := v
    if r == 0 || t1 - t0 < best then best := t1 - t0
  IO.println s!"{label}\t{best.toFloat / 1e6}\t{check}"

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 1000000
  let r := Nat.sqrt n
  let x := iota (r * r)
  let m := (x.reshape? [r, r]).get!
  let v := iota r
  let mm := ((iota 10000).reshape? [100, 100]).get!
  let idx : NDArray Int := NDArray.ofFn [r] fun i _ => (((i.headD 0) * 7919) % r : Nat)
  -- The keys of the searches: `0, …, r * r - 1` in another order, divided by `r`, so in `[0, r)`.
  let keys := NDArray.ofFn [r * r] fun i _ => (((i.headD 0) * 7919) % (r * r)).toFloat / r.toFloat
  -- `v` in another order, and the permutation that sorts it.
  let w := v.take! idx (some 0)
  let sorter := w.argsort! (some 0)
  -- `0, …, r - 1` in another order, each `r` times, for `unique` and `isin`.
  let dup := NDArray.ofFn [r * r] fun i _ => (((i.headD 0) * 7919) % r).toFloat
  let small := iota 100
  let a3 := ((iota 10000).reshape? [100, 10, 10]).get!
  let b3 := ((iota 10000).reshape? [10, 10, 100]).get!
  let reps := 5
  time "elementwise add" reps fun _ => (x + x).foldl (· + ·) 0
  time "multiply by a scalar" reps fun _ => (x * 2).foldl (· + ·) 0
  time "broadcast add (matrix + row)" reps fun _ => (m + v).foldl (· + ·) 0
  time "transpose (copy)" reps fun _ => m.transpose.foldl (· + ·) 0
  time "sum along axis 0" reps fun _ => (m.sum (some [0])).foldl (· + ·) 0
  time "sum along axis 1" reps fun _ => (m.sum (some [1])).foldl (· + ·) 0
  time "sum of all entries" reps fun _ => m.sum.foldl (· + ·) 0
  time "slice [::2] (copy)" reps fun _ => (m.index! [.slice { step := some 2 }]).foldl (· + ·) 0
  time "matmul 100x100" reps fun _ => (mm.matmul mm).foldl (· + ·) 0
  time "tensordot (axes 2)" reps fun _ => (a3.tensordot b3 2).foldl (· + ·) 0
  time "tensordot (axes [0], [0])" reps fun _ =>
    (NDArray.tensordotAxes! mm mm [0] [0]).foldl (· + ·) 0
  time "exp" reps fun _ => x.exp.foldl (· + ·) 0
  time "mean along axis 1" reps fun _ => (m.mean (some [1])).foldl (· + ·) 0
  time "max along axis 0" reps fun _ => (m.max (some [0])).foldl (· + ·) 0
  time "var along axis 0" reps fun _ => (m.var (some [0])).foldl (· + ·) 0
  time "var along axis 1" reps fun _ => (m.var (some [1])).foldl (· + ·) 0
  time "std along axis 1" reps fun _ => (m.std (some [1])).foldl (· + ·) 0
  time "argmax along axis 0" reps fun _ => (m.argmax (some 0)).foldl (· + ·.toFloat) 0
  time "argmax along axis 1" reps fun _ => (m.argmax (some 1)).foldl (· + ·.toFloat) 0
  time "cumulative sum along axis 1" reps fun _ => ((m.cumulativeSum? (some 1)).getD m).foldl (· + ·) 0
  time "where (matrix > row)" reps fun _ =>
    (NDArray.«where» (m.greater v) m v).foldl (· + ·) 0
  time "flip along axis 0" reps fun _ => (m.flip! (some [0])).foldl (· + ·) 0
  time "roll along axis 1" reps fun _ => (m.roll! [3] (some [1])).foldl (· + ·) 0
  time "concat along axis 0" reps fun _ => (NDArray.concat! [m, m] (some 0)).foldl (· + ·) 0
  time "take 1000 rows" reps fun _ => (m.take! idx (some 0)).foldl (· + ·) 0
  time "sort along axis 1" reps fun _ => (m.sort! (some 1)).foldl (· + ·) 0
  time "searchsorted (keys in a row)" reps fun _ => (v.searchsorted keys).foldl (· + ·.toFloat) 0
  time "searchsorted with sorter" reps fun _ =>
    (w.searchsortedSorter! keys sorter).foldl (· + ·.toFloat) 0
  time "unique_values" reps fun _ => dup.uniqueValues.foldl (· + ·) 0
  time "unique_counts" reps fun _ =>
    let u := dup.uniqueCounts
    u.1.foldl (· + ·) 0 + u.2.foldl (· + ·.toFloat) 0
  time "unique_inverse" reps fun _ =>
    let u := dup.uniqueInverse
    u.1.foldl (· + ·) 0 + u.2.foldl (· + ·.toFloat) 0
  time "isin (100 values)" reps fun _ =>
    (NDArray.isin dup small).foldl (fun acc b => if b then acc + 1 else acc) 0
  time "set every other row" reps fun _ =>
    (m.setIndex! [.slice { step := some 2 }] v).foldl (· + ·) 0
  time "arange (float)" reps fun _ =>
    (NDArray.arangeFloat! 0 (r * r).toFloat 1 : NDArray Float).foldl (· + ·) 0
  time "linspace" reps fun _ => (NDArray.linspace (0 : Float) 1 (r * r)).foldl (· + ·) 0
  time "meshgrid (two vectors)" reps fun _ =>
    (NDArray.meshgrid [v, v]).foldl (fun acc g => g.foldl (· + ·) acc) 0
  time "tril" reps fun _ => (m.tril! 0).foldl (· + ·) 0
  time "diff along axis 0" reps fun _ => (m.diff! 1 0).foldl (· + ·) 0
  time "diff along axis 1" reps fun _ => (m.diff! 1 1).foldl (· + ·) 0
  time "broadcast_arrays (column, row)" reps fun _ =>
    (NDArray.broadcastArrays! [(v.reshape? [r, 1]).get!, (v.reshape? [1, r]).get!]).foldl
      (fun acc g => g.foldl (· + ·) acc) 0
