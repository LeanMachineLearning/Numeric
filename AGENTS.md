# Working on Numeric

Numeric is Lean's NumPy: n-dimensional arrays with the operations of the Python array API standard,
each with theorems that say what it computes. See `PLAN.md` for the plan. This file lists the
conventions that every change follows.

## Repositories

* `Numeric` (this repository) is Mathlib-free: it depends on Lean core only. CI fails if Mathlib
  appears. Its correspondence with Mathlib (`Matrix`, `Finset.sum`, …) lives in
  [NumericTheory](https://github.com/LeanMachineLearning/NumericTheory).
* The toolchain is `leanprover/lean4:v4.37.0`.

## Hex's standards

Numeric and NumericTheory follow the standards of [Hex](https://github.com/kim-em/hex-dev)
(`SPEC/design-principles.md` and `PLAN/Conventions.md` there), as decided on 17 December 2026.
Read them before a design change. The rules they add to the ones below:

* **Specifications as definitions.** A public function may be a simple specification that the
  kernel can evaluate, with its fast implementation in a `*Impl` twin registered by a proved
  `@[csimp]` equality. Never `@[implemented_by]`, which is unverified. New code follows this
  where the fast shape conflicts with a readable specification; existing code moves to it
  progressively.
* **Fallbacks need a reason.** A total form of a partial helper (a `getD` default, a `panic!` or
  `default` branch) is admissible only with a theorem that the branch is unreachable on the inputs
  the public API passes, or an audited value that is safer than failing, stated in its docstring.
* **Core namespaces.** Results about Lean core's types live in `Numeric/ForLean/` under the core
  namespace (`List.foo`, `Nat.foo`, `Array.foo`) with a name that describes the statement. A
  lemma copied from Batteries or Mathlib keeps its upstream name and signature, and a comment
  says it goes once it lands in core.
* **Encapsulated representation.** Outside Numeric's own modules (NumericTheory, `scripts/`,
  `NumericTests`, users), an `NDArray` is built and read through its API only: `shape`, `a[i]`,
  `toArray`, `toList`, `ofFn`, `gather`, `NDArray.ext` and the operations. Never its fields `buf`
  and `size_buf`, its constructor, or a destructuring `obtain ⟨s, b, h⟩ := a`. So the storage can
  change (`Bool`, `UInt8` and `Int8` moved to a `ByteArray`) without touching them.
* **Benchmarks state their complexity.** Each benchmark declares the expected scaling of the
  operation; a measured scaling that does not fit is a bug to investigate.
* **A headline theorem per area.** Each area has one theorem stating what its public functions
  compute end to end; intermediate lemmas compose into it.
* **No coined words.** Names use standard mathematical or programming terms, or describe what
  the declaration says; no vocabulary from issues or from the history of a change.

Two of Numeric's own rules are stricter than Hex's and stay: no `@[extern]` (Hex admits audited
ones with a written contract) and no `sorry` on `main` (Hex admits it in proof skeletons).

### Specifications with a `@[csimp]` twin

Settled by the pilot of `PLAN-specs-as-definitions.md` (`permuteDims`, `transpose`, `setIndex`,
`sortBy`) and followed by phase 1, which gave 86 operations a twin; copy one of them.

* **Layering.** An area with fast code has up to three code modules, from the bottom up:
  - `Numeric/NDArray/<Area>/Defs.lean`: the non-array helpers that the specifications and the fast
    code share (shapes, index maps, bounds), exposed.
  - `Numeric/NDArray/<Area>/Impl.lean`: the twins `fooImpl` and the buffer kernels, with the lemmas
    their code needs to compile; not exposed, except where a statement must unfold them (`Basic`,
    `Affine`). The longer theorems about them, which the `@[csimp]` proofs use, are in
    `Numeric/Properties/NDArray/<Area>/Impl.lean`.
  - `Numeric/NDArray/<Area>.lean`: the specifications, the `@[csimp]` theorems
    `foo_eq_fooImpl : @foo = @fooImpl`, and the compositions. It `public import`s its `Impl` module
    and that module's properties, so that importing the area gives everything as before; it may
    `import all` its `Impl` module to unfold short twins in the `@[csimp]` proofs (`Sum.lean`).

  A module compiles a call to `foo` only if it sees the `@[csimp]` theorem, so the theorem sits in
  the area module, before any caller. Buffer kernels shared between areas live under
  `Numeric/Storage/` (`Sort`, `Unique`, `Reduce`, `Matmul`), with their properties under
  `Numeric/Properties/Storage/`. A twin calls only twins and kernels of its own area and anything
  from lower modules: never its own area's specifications or compositions, which sit above it.
  When it needs one, its `Impl` module gets a computable copy, listed as a kernel (`diffIterImpl`,
  `zipWith3Gen`). Two areas differ: `Contraction/Impl` sits above `Linalg`, whose `tensordot?` and
  `matmulND?` its twins call, and `Fiber` and `Scan` are modules below `Reduce` and `Statistics`.
  `lake test` checks the placement: twins and kernels only in `Impl` or `Numeric.Storage` modules,
  specifications and compositions never in an `Impl` module. The properties module
  `Numeric/Properties/NDArray/<Area>.lean` keeps the public theorems about `foo`, proved from the
  specification (`getElem_ofFn`, `getElem_gather`) or by rewriting with `foo_eq_fooImpl`.
* **Compilation.** A specification is `noncomputable`: it emits no code, and a missing `@[csimp]`
  is a compile error, never a slow path. The compiler replaces `foo` by `fooImpl` before
  specializing, so the C code of the callers is the code they had before, `fooImpl` for `foo`.
  `lakefile.toml` turns on `linter.csimpNoncomputable`, so a `@[csimp]` theorem about a computable
  definition fails `lake build --wfail`.
* **Visibility.** A specification is `@[expose] noncomputable def`, and so is every definition its
  body uses (`gather`, `scatter`, `lane`, index maps, shapes): the kernel unfolds only exposed
  definitions of other modules. The compositions built on specifications (`sort?`, `concat?`,
  `matmul?`, the elementwise functions, …) are exposed too, so that the kernel evaluates them.
  Twins and buffer kernels are not exposed. Exposing a definition is for the kernel: proofs in
  other modules still use its theorems, not `unfold`.
* **Review.** Every array operation is a wrapper (an `!` version or an `AnyNDArray` dispatcher), a
  specification with a twin, a twin, or one of the definitions that `NumericTests/SpecReview/*.lean`
  lists by family: `compositions`, built only from specifications, other compositions and plain
  logic (no buffer, no twin, no speed-only case split, no well-founded recursion); and `kernels`,
  buffer kernels used only inside twins. A new operation goes in one of these groups; a
  composition that needs a speed-only shortcut gets a twin instead. `lake test` enforces it
  (`NumericTests/SpecCoverage.lean`): it fails on an operation in no group, on a listed composition
  that calls a twin or a kernel, and on a kernel called by anything but a twin or another kernel.
* **Kernel evaluation.** `NumericTests/Decide*.lean`, `module`s as users' files are, evaluate the
  specifications by `decide +kernel` on small integer arrays (one file per family). `ofFn` is a fold
  over `List.finRange`, so plain `decide` also works on arrays of up to about 130 entries, beyond
  which it reaches the recursion limit. A false `decide +kernel` reports that it got stuck, not
  that the proposition is false. Simple `Float` arithmetic reduces in the kernel
  (`1.0 + 1.0 == 2.0`), but the tests of float operations such as `mean` and `var` use an integer
  model of `FloatOps` (`DecideReductions.lean`). A specification uses no
  well-founded recursion (use fuel, as `List.mergeSortFuel`), and none of the core definitions that
  do not reduce in other modules: `Nat.fold` (not exposed; use `Fin.foldl` or a fold over
  `List.finRange`) and `List.mergeSort`/`List.merge` (well-founded; use `List.mergeSortFuel`). A
  derived instance it uses must be `deriving @[expose] DecidableEq`. `Array.all` and `Array.any` do
  not reduce in the kernel either: use `List.all` on `toList`.
* **Proofs.**
  - A public theorem cannot unfold a twin that is not exposed: state `shape_fooImpl` (by `rfl`)
    first, and convert bounds with `rwa [shape_fooImpl] at hj`.
  - Inside `a[j]'h`, rewrite a twin with `getElem_of_eq` or `simp only [foo_eq_fooImpl]`; `rw` and
    `unfold` fail on the dependent bound. `simp only [foo, getElem_ofFn]` can leave `x = x` with
    different bound proofs: close it with `exact getElem_ofFn ..`.
  - Proofs use `getElem_ofFn` and `toArray_ofFn`, never the unfolding of `ofFn`.
* **Twins.** A twin keeps the specification's default arguments, or the `@[csimp]` statement does
  not typecheck. A shortcut that exists only for speed moves into the twin (`indexImpl` skips the
  copy when nothing needs copying). A theorem moved into a code module keeps its namespace. Inside
  an `@[expose] public section`, writing `@[expose]` on a definition is redundant and warns.

## Lean conventions

* Every file starts with the copyright header, `module`, `public import`s, a module docstring, then
  `@[expose] public section`. Copy the start of `Numeric/NDArray/Basic.lean`.
* `lia` instead of `omega`. `lia` does not treat a product or a quotient of two variables as an
  atom: `generalize` such terms first.
* No `sorry`, no `native_decide`, no `bv_decide` (CI checks the first two).
* `lake build --wfail` must pass: no warnings. Deprecated names (`if_pos`, `dif_pos`, …) are
  warnings; use `simp only [h, ↓reduceIte]`, `↓reduceDIte` or `split` instead.
* `lake env lean File.lean` ignores the package options (`autoImplicit = false`): check files with
  `lake build Module.Name`.

## Code and properties

* `Numeric/<Area>.lean` and `Numeric/NDArray/<Area>.lean` hold the code: the definitions, and only
  the lemmas the code needs to compile (index bounds, affine certificates, sizes, and the
  `@[csimp]` theorems of twins with the lemmas they use).
* `Numeric/Properties/<same path>` holds the properties of that code: the `shape_*` and `getElem_*`
  theorems, when `?` versions succeed, and the other properties (sorting permutes and sorts each
  lane, …). A simple definition used only to state or prove a property also goes there. The
  properties file starts with `public import Numeric.<Area>` and `import all Numeric.<Area>`, so
  that its proofs can unfold the code.
* The twins and buffer kernels of the operations on arrays (definitions whose type mentions
  `NDArray` or `AnyNDArray`) are not exposed; the specifications, the definitions they use and the
  compositions built on them are, so that the kernel can unfold them ("Specifications with a
  `@[csimp]` twin" above). Other modules and packages use the
  properties of the operations, exposed or not, rather than unfolding them. The other definitions
  of these files (predicates, shapes, index maps, instances) are `@[expose]`. `Shape`, `Storage`,
  `NDArray/Basic`, `NDArray/Affine` and the data types stay exposed.
* A statement must typecheck without unfolding an operation: a bound about the result
  (`hj : InBounds j (op a).shape`) passed where a bound about the argument is expected is converted
  through the operation's shape lemma, `(by simpa using hj)`. Proofs of theorems about hidden
  definitions use tactics (`by rfl`), not the term `rfl`.
* A code file may import the properties of the modules it imports, to use them in its proofs.
* A result about Lean core's definitions only, whose statement and proof mention none of Numeric's
  definitions, goes in `Numeric/ForLean/<Topic>.lean` (`Nat`, `List`, `Array`, `Fold`, `Float`),
  which import Lean core only: candidates for Lean core or Batteries. Look there before proving a
  fact about lists, arrays, folds or natural numbers.

## Specifications

* An array `a : NDArray α` has a shape `a.shape : List Nat` and its entries in row-major order. Its
  entry at a valid multi-index `i` (`InBounds i a.shape`) is `a[i]`. Two arrays are equal exactly
  when they have the same shape and the same entries (`NDArray.ext`).
* Every operation comes with a `shape_*` theorem and a `getElem_*` theorem, in its properties file,
  giving each entry of the result in terms of the entries of the arguments. Operations that can fail come in a `?` version
  returning `Option` or `Except`, with a theorem saying when it succeeds, and a version that panics.
* State `getElem` theorems as core does for `Array.getElem_map`: the bound hypothesis is about the
  result (`hj : InBounds j (op a).shape`), and the right-hand side converts it. A `rw` with a
  lemma whose bound hypothesis mentions another expression of the same shape fails.
* Build arrays with `NDArray.ofFn` (specification `getElem_ofFn`) or `NDArray.gather` (the entry at
  `j` is `a[g j]`, specification `getElem_gather`). Same-shape entrywise operations use `map` and
  `zipWithSameShape`; broadcasting operations use `zipWith`/`zipWith?`/`zipWith!`.
* Theorems hold for every element type: never assume anything about `Float` arithmetic. Where the
  order of evaluation matters (folds), the specification fixes it. Properties that need an order
  (sorted, first maximum, NaN handling) take `[LawfulSortOrder α]` or `[LawfulNaNOrder α]`, which
  hold for the floats: `Numeric/Properties/FloatOrder.lean` proves the laws of float comparisons from
  core's model of `Float`.
* A panicking version `f!` gets `f!_eq (h : f? = some r) : f! = r` (or `.ok r`).
* `lake test` runs `NumericTests/SpecCoverage.lean`, which fails when an array operation has no
  theorem: a new operation needs its theorems in the same change. It prints the operations whose
  theorems neither give entries nor reduce them to specified operations, and the specifications
  with a `@[csimp]` twin.
* Follow NumPy's behavior, which the differential tests check, also where it departs from the array
  API standard; say so in the docstring.

## Performance

The code that runs is the code that is proved: no `implemented_by`, `extern` or `unsafe`. Speed
comes from how the definitions compute, and each fast definition is proved to meet the
specification.

* Never compute a `List Nat` multi-index per entry: `NDArray.ofFn`, `gather`, `unflattenIndex` and
  `flatIndex` cost 100–300 ns per entry. Compute index data once per call (strides, tables) or once
  per row, then run a tight loop over positions in the buffers. `ofFn` is for specifications,
  0-dimensional results and fallbacks.
* Loop with `ufold` (`Storage.lean`): it is `Nat.fold` (`ufold_eq_fold`) computed with a `UInt32`
  counter, or a `USize` one for larger bounds. A `UInt32` index converts to a small `Nat`, which
  lets the C compiler drop the checks of `Nat` arithmetic. Do not use `Nat.fold`, `Fin.foldl`,
  `for` loops or lists in hot loops.
* Reuse the kernels, which carry their proofs:
  * **Building buffers:** `Storage.ofFn`/`ofFn2`, row by row with `push`, or, for the byte
    buffers (`Storage.fill`, where `push` is a call into the runtime), with `set` into a buffer
    from `Storage.replicate`. Prefer them to loops of `push`, and `appendSlice` (a copy of memory
    for the byte buffers) to a loop copying a contiguous block.
  * **In-place rewrites:** `mapSame`, `zipWithSame`, `mapRowsSame`, used when the result has the
    type of an argument. They write in place when the buffer is not shared.
  * **Broadcasting:** `zipWithRows`, `zipWithIntoLeft`/`Right`, `zipWith3Rows`.
  * **Copies:** `gatherAffine` (with an odometer over the outer axes), `gather3`, `gatherAxis`,
    `concatRows`, `appendSlice`, `rollRows`.
  * **Reductions and cumulative operations:** `reduceBlock`, `scanBlock`, `argRange`.
  * **Products:** `matmulBuf`, four entries at a time with `UInt32` counters.
* Keep each entry's floating-point operations in the specified order. Reordering loops is fine
  when every output entry still sees the same sequence of operations, e.g. accumulating rows into
  an output buffer, or computing four independent entries at once.
* In-place writes need an unshared buffer. Start from a buffer the function owns, and read the
  entry being replaced from that buffer itself.
* `let rec` loops inside a `@[specialize]` function are not specialized: write loops as
  top-level `@[specialize]` definitions or through `ufold`. Check hot loops in
  `.lake/build/ir/*.c`. A good loop has `double` locals and no `lean_apply_*` or
  `lean_box_float`.
* Arrays of any data type: `a.arr : NDArray a.dtype.type` has the storage
  `DType.instStorage a.dtype`, chosen when the program runs, and code written for it compiles once
  for every data type, with boxed entries and indirect calls, even inside a `match` on the data
  type. Branch on the data type and view the arrays at the Lean type of each branch (`dtype_match%`
  in `Numeric/AnyCast/Impl.lean`, or `let x : NDArray Float := x`), and give typed results their
  type (`(x.sum? axis keepdims : Option (NDArray Int64))`): elaborated against `NDArray dt.type`, a
  call takes the generic instance. Cast with `castToD` (one loop per pair of data types), and write
  the operation of each data type in its branch, not as `DType.add dt`, which stays a call through
  the data type. The twins of `Numeric.AnyArith` and `Numeric.AnyReduce` follow this pattern.
* Measure with `python/bench.py`, which compares with NumPy (next section).

## Benchmarks

`python/bench.py` times the operations of `numeric-cli` through `numeric-bench`, and the same
computations in NumPy, on the same inputs and the same core.

```
lake build numeric-bench
.venv/bin/python python/bench.py run [-k FILTER] [--quick]   # records bench-results/<commit>.json
.venv/bin/python python/bench.py report FILE                 # tables, scaling, disagreements
.venv/bin/python python/bench.py compare BEFORE.json AFTER.json
.venv/bin/python python/bench.py check [-k FILTER]           # every case once, no timing
```

* **How it measures.** Both libraries run pinned to one of the fastest cores (on hybrid processors
  the slow cores take up to twice as long), NumPy's BLAS on one thread. Each case repeats the
  computation in batches that grow until a batch lasts a fifth of the budget (200 ms by default),
  then times five batches; the report gives the median time per repetition. Numeric's results stay
  in memory while timed (`NumericCli.Out.keep`) and are written once, outside the timing, to be
  compared with NumPy's: bit for bit (`exact`) or within a relative 10⁻¹² (`close`).
* **Adding a benchmark.** Each operation of `numeric-cli` has at least one, in
  `python/benchmarks/defs/<area>.py`, or a reason in that module's `UNBENCHMARKED`;
  `python/test_benchmarks.py` checks this, and runs every case once against NumPy. A benchmark
  states its complexity in `n`, the number of entries of its main input (`complexity="n log n"`),
  its sizes (by default 10, 10³, 10⁵ and 10⁷: per-call overhead, first-level cache, second-level
  cache, memory), and its parameters, after NumPy's own benchmarks (`numpy/benchmarks`): data
  types, axes, square/tall/wide layouts, data orders for sorting, densities for masks. The report
  fits the measured scaling and flags a benchmark whose exponent is off the declared one.
* **Application kernels.** `python/benchmarks/npbench.py` and `scripts/NumericBench/Apps.lean` hold
  kernels after NPBench (<https://github.com/spcl/npbench>), written from their definitions, at its
  sizes S and M.
* **Reference loops.** `numeric-bench reference` times plain loops over `FloatArray`
  (`scripts/NumericBench/Reference.lean`): what Lean's compiled code reaches on the machine, apart
  from Numeric's own code.
* **Data-type dispatch.** An operation of `numeric-cli` receives `AnyNDArray`s and dispatches on
  their data types. The dispatchers (`withNum`, `withAny`, …) and the builders of operations
  (`cli_binary`, …) are macros that copy the operation into each branch, so that each copy compiles
  for its type. A function taking a type-polymorphic continuation compiles it once, through
  instance arguments, with boxed entries: `add` of 10⁶ `float64`s took 31 ms that way instead of
  1.5 ms. `typed.add`, benchmarked next to `add`, shows the remaining cost of the dispatch. Write
  new dispatchers as macros, and mark generic helpers `@[specialize]`.

## Differential tests against NumPy

* `numeric-cli` (`scripts/`) runs one operation on `.npy` files. Each area registers its operations
  as a list of `NumericCli.Op` in its own file `scripts/NumericCli/<Area>.lean`, added to `allOps` in
  `scripts/NumericCliMain.lean`. Reject what NumPy rejects with `reject` (exit code 2).
* Each area has its tests in `python/test_<area>.py`, using `harness.check` and the strategies of
  `python/strategies.py`. `check` compares dtypes, shapes and entries; floats are compared bit for
  bit, any NaN matching any NaN, and complex numbers part by part. When NumPy raises, Numeric must
  reject. `strategies.ALL_DTYPES` lists the real data types, `DTYPES` all 13.
* An operation on a list of arrays takes them as inputs before its other arguments (`Op` arity 0,
  see `NumericCli.Join.listOp`). An operation with several results writes them to `OUT_0.npy`,
  `OUT_1.npy`, …; test it with `harness_multi.check_multi`.
* Run them with `.venv/bin/python -m pytest python -q` after `lake build numeric-cli`. The venv has
  `numpy==2.5.5`, `hypothesis` and `pytest` (`python/requirements.txt`). Use
  `HYPOTHESIS_PROFILE=thorough` before committing a new area.
* For floating-point results that depend on the order of evaluation or on the C library, test with
  values for which the result is exact (small integers), or compare with a tolerance and say why.
