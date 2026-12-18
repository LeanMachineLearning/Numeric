import NumericCli.All
import NumericBench.Apps
import NumericBench.Reference

/-!
# `numeric-bench`

Times the operations of `numeric-cli` and the application kernels of `NumericBench.Apps`.
`python/bench.py` prepares the inputs, runs the same computations in NumPy, checks that the results
agree and reports both timings.

```
numeric-bench list
numeric-bench once OP OUT IN... ARG...
numeric-bench time OP BUDGET_MS OUT IN... ARG...
numeric-bench reference NAME N BUDGET_MS
```

* `list` prints the operations, with their number of input arrays.
* `once` runs an operation once and writes its result, as `numeric-cli` does.
* `time` runs it once and writes its result, then times it with the results kept in memory: it
  repeats the operation in batches, doubling the batch until it lasts a fifth of the budget, then
  times five batches. It prints `{"iterations": n, "batch_ns": [...]}`, the batch size and the
  duration of each batch in nanoseconds.
* `reference` times a loop of `NumericBench.Reference` on arrays of `N` entries, in the same way.

The inputs are read through a reference at each repetition, so that the compiler cannot compute the
operation once for all repetitions, and the results are kept in a reference, so that it cannot drop
them. The operations that read their own inputs (those taking a list of arrays) read them from
memory after the first run (`NumericCli.loadArray`), so that no timing includes reading files.
-/

open Numeric NumericCli

/-- The operations that `numeric-bench` runs. -/
def benchOps : List Op := allOps ++ NumericBench.Apps.ops

/-- Times `k n` (which runs `n` repetitions and returns their duration in nanoseconds) on batches
whose size doubles until a batch lasts `budget / 5`, then on five batches of that size. Stops
earlier when one repetition alone exceeds the budget. Returns the batch size and the durations. -/
def timeBatches (k : Nat → IO Nat) (budgetNs : Nat) : IO (Nat × Array Nat) := do
  let target := budgetNs / 5
  let mut n := 1
  let mut t ← k 1
  while t < target && n < 1000000000 do
    -- Aim directly at the target, without growing more than tenfold at once.
    n := if t == 0 then n * 10 else max (n * 2) (min (n * 10) (n * target / t + 1))
    t ← k n
  let batches := if t ≥ 2 * budgetNs then 1 else if t ≥ budgetNs then 3 else 5
  let mut ts := #[t]
  for _ in [1:batches] do
    ts := ts.push (← k n)
  return (n, ts)

/-- Prints the result of `timeBatches` as a JSON object. -/
def report (r : Nat × Array Nat) : IO Unit :=
  IO.println s!"\{\"iterations\": {r.1}, \"batch_ns\": {r.2.toList}}"

/-- Runs `o` on the inputs `n` times, keeping its results in memory, and returns the duration in
nanoseconds. -/
def batch (o : Op) (ins : IO.Ref (List AnyNDArray)) (args : List String)
    (results : IO.Ref (Array AnyNDArray)) (n : Nat) : IO Nat := do
  let t0 ← IO.monoNanosNow
  for _ in [0:n] do
    results.set #[]
    let xs ← ins.get
    let _ ← o.run (.keep results) xs args
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- Runs the reference loop `name` `n` times and returns the duration in nanoseconds. -/
def referenceBatch (name : String) (ins : IO.Ref (FloatArray × FloatArray))
    (out : IO.Ref FloatArray) (acc : IO.Ref Float) (n : Nat) : IO Nat := do
  let t0 ← IO.monoNanosNow
  for _ in [0:n] do
    out.set .empty
    let (a, b) ← ins.get
    let _ ← NumericBench.Reference.run name a b out acc
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- Finds an operation and loads its inputs. -/
def prepare (op : String) (rest : List String) : IO (Option (Op × List AnyNDArray × List String)) := do
  match benchOps.find? (·.name == op) with
  | none => return none
  | some o =>
    let inputs ← (rest.take o.arity).mapM fun (p : String) => AnyNDArray.load p
    return some (o, inputs, rest.drop o.arity)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["list"] =>
    for o in benchOps do
      IO.println s!"{o.name}\t{o.arity}"
    return 0
  | "once" :: op :: out :: rest =>
    let some (o, inputs, extra) ← prepare op rest | reject s!"unknown operation {op}"
    o.run (.file out) inputs extra
  | "time" :: op :: budget :: out :: rest =>
    let some budget := budget.toNat? | reject s!"budget {budget} is not a number of milliseconds"
    let some (o, inputs, extra) ← prepare op rest | reject s!"unknown operation {op}"
    -- An operation reading its own inputs reads them from memory after this first run.
    loadedArrays.set (some [])
    let code ← o.run (.file out) inputs extra
    if code != 0 then return code
    let ins ← IO.mkRef inputs
    let results ← IO.mkRef #[]
    report (← timeBatches (batch o ins extra results) (budget * 1000000))
    return 0
  | ["reference", name, n, budget] =>
    let some n := n.toNat? | reject s!"size {n} is not a number"
    let some budget := budget.toNat? | reject s!"budget {budget} is not a number of milliseconds"
    let a := NumericBench.Reference.iota n
    let ins ← IO.mkRef (a, a)
    let out ← IO.mkRef FloatArray.empty
    let acc ← IO.mkRef 0
    unless ← NumericBench.Reference.run name a a out acc do
      return ← reject s!"unknown reference loop {name}"
    report (← timeBatches (referenceBatch name ins out acc) (budget * 1000000))
    return 0
  | _ =>
    IO.eprintln "usage: numeric-bench list | once OP OUT IN... ARG... | time OP BUDGET_MS OUT IN... ARG... | reference NAME N BUDGET_MS"
    return 1
