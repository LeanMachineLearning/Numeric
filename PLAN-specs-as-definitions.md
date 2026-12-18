# Plan: specifications as definitions

Numeric follows Hex's standards (`AGENTS.md`), whose first rule makes the public name of an operation
a short specification that the kernel can evaluate, with the fast code in a `*Impl` twin that a
proved `@[csimp]` equality substitutes at compile time. This plan moves Numeric to that shape. The
end state: every array operation is a wrapper, a short composition of specified operations, or a
specification with a proved fast twin; `lake test` checks it; speed and the statements of all
existing theorems are unchanged.

## Where Numeric starts

An inventory of the 524 array definitions of the code modules (17 December 2026):

| Kind | Definitions | Change |
|---|---|---|
| `!` versions and `AnyNDArray` dispatchers | 126 | none: they are short wrappers |
| Short compositions (at most 8 lines, no buffer access) | 271 | review: most already read as specifications |
| Buffer kernels (use `buf`, the constructor or `Storage.*`) | 57 | specification + `@[csimp]` twin |
| Long compositions (more than 8 lines) | 70 | specification + `@[csimp]` twin |

So 126 twins to write (`Npy.decode`, which reads files, stays as it is), by family:

| Family | Twins to write | Short compositions to review |
|---|---|---|
| Gathers and layout | 32 | 45 |
| Zips, maps and broadcasting | 16 | 112 |
| Reductions and scans | 14 | 47 |
| Indexing and assignment | 25 | 23 |
| Order, sets, search, histograms | 21 | 21 |
| Linear algebra and creation | 18 | 21 |

The entry theorems already state what most specifications say (`getElem_*` gives each entry as a
formula, `NDArray.ext` turns it into an equality of arrays), so most `@[csimp]` proofs are short:
the shape theorem, then the entry theorem of the fast version against `getElem_ofFn` or
`getElem_gather` of the specification.

## The pattern

As the pilot wrote it for `transpose` (`Numeric/NDArray/Manipulation.lean`):

```lean
/-- NumPy's `a.T`: the entry at `j` is the entry of `a` at `j.reverse`. This is the specification;
the code is `transposeImpl` (`transpose_eq_transposeImpl`). -/
@[expose] noncomputable def transpose (a : NDArray α) : NDArray α :=
  a.gather a.shape.reverse List.reverse fun _ hj => by simpa using hj.reverse

/-- `transpose` as `permuteDimsImpl` with the axes in reverse order. -/
def transposeImpl (a : NDArray α) : NDArray α :=          -- today's definition
  a.permuteDimsImpl (List.range a.ndim).reverse (isPermutation_reverse_range _)

theorem transpose_eq (a : NDArray α) : a.transpose = a.permuteDims … := by
  apply NDArray.ext …                                      -- shapes, then entries

/-- The code of `transpose` computes `transpose`. -/
@[csimp] theorem transpose_eq_transposeImpl : @transpose = @transposeImpl := by
  funext α _ a
  rw [transposeImpl, ← permuteDims_eq_permuteDimsImpl, transpose_eq]

-- then the callers of `transpose`, unchanged
```

- **Where:** all of this in the code module, in this order, before the first caller
  (`AGENTS.md`, "Specifications with a `@[csimp]` twin"). The properties module keeps the public
  theorems, statements unchanged, proved from the specification or by rewriting with the
  `@[csimp]` theorem (`lane_sortBy` is `rw [sortBy_eq_sortByImpl]; exact lane_sortByImpl …`).
- **What a specification may use:** `ofFn`, `gather`, `scatter` (the counterpart of `gather` for
  writes: `f j` written at `g j` for each `j` in row-major order, the last write winning), `map`,
  `full`, `lane`, other specified operations, `Fin.foldl` or folds over `List.finRange`,
  `List.mergeSortFuel` on a lane, the pairwise sum, `Option` for failure. Floating-point
  operations appear in exactly the order of the fast code, since the two must be equal as Lean
  terms. Every definition it uses is exposed, structurally recursive, and reduces in the kernel
  from another module.
- **What it may not use:** buffers, `Storage`, `ufold`, affine certificates, case splits that
  exist only for speed (`if k + 1 = a.ndim then a else …`), well-founded recursion, core's
  `Nat.fold` (not exposed) and `List.mergeSort`/`List.merge` (well-founded) directly.
- **`?` and `!` operations, and other callers:** they call the specification and compile through
  the `@[csimp]` theorem, so they need no twin. The specification goes on the operation that does
  the work: for assignments, `setIndex` on a resolved index is a `scatter`, and `setIndex?` stays
  a composition (resolve the items, check NumPy's errors, `setIndex`).
- **Names:** the specification takes the public name; the twin is `fooImpl`, its entry theorem
  `getElem_fooImpl` or `toArray_fooImpl` (or `lane_fooImpl`), the `@[csimp]` theorem
  `foo_eq_fooImpl`. Kernels that are already internal (`zipWithRows`, `reduceBlockWith`, …) keep
  their names inside the twins of new specifications (`zipWith`, `reduce`).
- **Theorems:** existing statements stay, so NumericTheory and users see no change. The entry
  theorems of the old definitions become theorems about `fooImpl`, used once in the `@[csimp]`
  proof.
- **Checks:** a `decide +kernel` example per specification in `NumericTests/Decide.lean`;
  `NumericTests/SpecCoverage.lean` lists the specification with its twin.

## Phase 0: what the pilot settled

The pilot (branch `csimp-pilot`) moved `permuteDims`, `transpose`, `setIndex` and `sortBy` to the
pattern; the answers are rules in `AGENTS.md`, "Specifications with a `@[csimp]` twin".

1. **Module layering.** The `@[csimp]` theorem goes in the code module, after the twin and before
   the callers. In the properties module, as the first version of the pairwise sum has it, every
   caller compiled in the code module itself would need its own twin (`sumMap?` got `sumMapImpl?`;
   `permuteDims` would add three, for `permuteDims?`, `matrixTranspose` and `moveaxis?`, and
   `sortBy` three, for `sort`, `sort?` and `sort!`), and a module importing only the code module
   could not call the specification. The cost is moving the twin's entry theorem before the
   `@[csimp]` theorem: none for `permuteDims` (`getElem_gatherCert` is in `NDArray/Affine`), about
   70 lines of index-map lemmas for `transpose` and 100 for `setIndex`, and for `sortBy` the buffer
   sort (270 lines of code, 720 of proofs), which moved unchanged to the new pair `Numeric/Storage/Sort.lean`,
   `Numeric/Properties/Storage/Sort.lean`. The pairwise sum would move `reduceRuns_eq` and the
   `Reduce` lemmas it uses before `sum_eq_sumImpl`, or into a module pair below `Reduce`.
2. **Compilation.** The specifications emit no code; every caller now calls the twin, and the C
   code of the twins and of their callers is the code they had before (the IR of `NumericBench`:
   1576 functions, all identical up to the `Impl` names). Benchmarks (`numeric-bench`, best of 10
   runs alternating with the baseline): `transpose (copy)` 2.77 → 2.77 ms, `set every other row`
   (new, `setIndex!`) 2.36 → 2.36 ms, `sort along axis 1` 21.5 → 22.2 ms. The sort runs the same C
   code, specialized in `NumericBench.c`; its hot functions sit at other offsets of the binary
   (`mergeGo` at 48 instead of 0 modulo 64), a layout effect.
3. **Visibility.** Specifications are `@[expose] noncomputable def`, with every definition their
   body uses (`gather` is now exposed); twins and kernels are not. In a `module`, the kernel does
   not unfold a definition that is not exposed: `matrixTranspose`, a wrapper of the exposed
   `permuteDims`, does not evaluate. Wrappers that should evaluate are exposed in phase 2.
   `lakefile.toml` turns on `linter.csimpNoncomputable`.
4. **Kernel evaluation.** `NumericTests/Decide.lean` (a `module`) evaluates the four
   specifications by `decide +kernel`; each check takes well under a second. Plain `decide` fails
   on every array, since the elaborator does not unfold `Storage.ofFn`'s well-founded loop `uloop32`:
   making it work would mean a specification for `ofFn` itself, a structural fold with `ufold` as
   its twin. Two core definitions do not reduce from another module: `Nat.fold` (hence `scatter`
   uses `Fin.foldl`) and `List.mergeSort` (hence `List.mergeSortFuel`, equal to it by
   `List.mergeSortFuel_eq_mergeSort`). `setIndex?` does not evaluate yet: `resolveItems` is a
   well-founded recursion, and `IndexItem`'s derived `DecidableEq` is not exposed
   (`deriving @[expose] DecidableEq` fixes the latter).

**Status:** done for the four operations, with `lake build --wfail`, `lake test`, the differential
tests and the benchmarks. `NumericTests/SpecCoverage.lean` reads the `@[csimp]` theorems from
`Lean.Compiler.CSimp.ext` and lists the specifications with a twin (4); the CI gate waits for
phase 3. Before phase 1: the pairwise sum adopts the layering of question 1.

## Phase 1: what the families did

**Status:** done on 17 December 2026. The six families gave 80 more operations a `@[csimp]` twin,
86 with the pilot's and the pairwise sum's, out of 615 array operations; every existing theorem
statement is unchanged, all differential tests pass, and the benchmarks and the generated C code are
the same up to names (best-of-runs within ±1%). `AGENTS.md` records the proof patterns they found.

- **Foundations.** `ofFn`, `ofArray`, `full`, `map`, `mapSame`, the same-shape and broadcast zips and
  `reshape` are specifications with twins. `ofFn` is a fold over `List.finRange`, so plain `decide`
  evaluates small arrays.
- **New module pairs** for kernels with long proofs: `Storage/Reduce`, `Storage/Unique`,
  `Storage/Matmul`, `NDArray/Fiber`, `NDArray/Scan`, and `NDArray/Contraction` above `Linalg`.
- **Kept as kernels inside twins** (their interfaces take buffers): `reduceBlockWith`,
  `reduceArgBlock`, `meanBlock`, `gatherAxisAux`, `padFrom`, `rollFrom`, `scatterIndex`,
  `scatterBlocks`, `scatterMask`, `scatterAxis`, `setFlat`, `takeAlongSame`, `maskIndexBy`,
  `linspaceBuild`, the zip row kernels.
- **No twin needed** (argument checks over specified operations): `sort?`, `argsort?`, `digitize?`,
  `bincountWeights?`, `quantile?`, the nan-quantiles, `concat?`, `stack?`, `tile?`, `repeat?`,
  `roll?`, `squeeze?`, `moveaxes?`, `arraySplit?`, `lexsort?`, `trimZeros?`, `insert?`, `put?`,
  `place?`, `deleteTarget`, the `?` reductions, `arange?`, `matmul?`, `tensordot?`, `dot?`.
- **A bug found on the way:** `var` along trailing axes recomputed the means for every output
  entry; it went from 271 ms to 0.52 ms.

**For phase 2:**
- expose the wrappers so that the kernel evaluates them (`sort`, `searchsorted`, `uniqueValues`,
  `isin`, `zipWith!`, the operators, `diff?`, `flatten`/`ravel`, `nonzeroBy`, `concat?`, `moveaxis?`,
  `broadcastTo?`, `matrixTranspose`), so that `setIndex?` and the others evaluate;
- `lexsort?` and `moveaxes?` go through `List.mergeSort`: use `List.mergeSortFuel`;
- `conjugate` keeps a case split that exists only for speed; `eye` (in `Basic`) has no twin yet;
- small cleanups: `MultiIndex.lean` should use `getElem_full`, and `Storage.toArray_foldl_push`
  belongs in `Properties/Storage.lean`;
- `python/bench.py` lacks `var`, `argmax`, `tensordot`, `searchsorted`, `unique` and `isin`; the
  families timed them with local copies of `NumericBench.lean`. Adding them would have caught the
  slow `var`.

**For phase 3:** the gate needs the list of kernels used only inside twins (above).

## Phase 2: what the review found

**Status:** done on 17 December 2026. The six families sorted every array definition without a
twin; the verdicts are in `NumericTests/SpecReview/{Gathers,Zips,Reductions,Indexing,Order,Linalg}.lean`.
`lake build --wfail`, `lake test` and the differential tests pass; the generated C code is the same
up to names, apart from the two speed fixes below.

| Family | (a) compositions | (b) kernels inside twins | (c) new twins |
|---|---|---|---|
| Gathers and layout | 45 | 8 | `moveaxesPerm`, `lexsortOrder` (sorting with fuel) |
| Zips, maps, data types | 109 | 5 | `eye` |
| Reductions and scans | 49 | 8 | none |
| Indexing and assignment | 28 | 10 | `insertPositions` (sorting with fuel) |
| Order, sets, search | 29 | 9 | none |
| Linear algebra and creation | 25 | 3 | `conjugate` (its speed-only case split) |

So 286 compositions, 43 kernels and 91 operations with twins out of 618. The compositions are
exposed, and about 300 new `decide +kernel` examples evaluate them (`NumericTests/Decide*.lean`):
`setIndex?`, `insert?`, `sort?`, `matmul?`, `concat?` and the elementwise functions now evaluate in
the kernel. `full` is `ofFn` again, now that `MultiIndex.lean` uses `getElem_full`.

- **What the kernel cannot evaluate:** float operations beyond simple arithmetic (`Float.floor`,
  `Float.ceil`, `Float.pow`, `Float.toUInt64`, conversions from integers, `FloatArray.size`), so
  `arange?` with a step, `logspace`, histograms, weighted bincounts and the quantile interpolation
  are tested on integer models or not at all; and `trimZeros?` (`String.toLower`).
- **Speed:** the new rows of `python/bench.py` (`var`, `std`, `argmax`, `tensordot`, `searchsorted`,
  `unique`, `isin`) found `argmax` along axis 0 at 19 times NumPy's time; a strided kernel brought it
  from 23 ms to 0.82 ms (NumPy 0.92 ms). The `eye` twin builds rows directly (`identity 3000`: 1.6 s
  to 1.0 s with the file output).
- **Still slow** (Numeric / NumPy, ms): `unique` 116 / 4.3 (NumPy hashes), `searchsorted` 98 / 12,
  `isin` 139 / 33 (one scan of the second array per entry), `sort` 23 / 4.6, `where` 8.1 / 1.2.

**For phase 3:** `NumericTests/SpecCoverage.lean` reads the six review files and fails on an array
operation that is neither a wrapper, a specification with a twin, a twin, nor listed. A
`@[csimp] argsortListFuel = argsortList` in `Storage/Sort` would make the `insertPositions` twin
unnecessary.

## Phase 3: the gate

**Status:** done on 18 December 2026. `NumericTests/SpecCoverage.lean` reads the six review files
and `lake test` fails on an array operation that is not a wrapper (an `!` version or an
`AnyNDArray` dispatcher), a specification with a `@[csimp]` twin, a twin, a listed composition or a
listed kernel; on a listed composition that calls a twin or a kernel, through the auxiliary
definitions Lean generates; and on a kernel called by a definition that is neither a twin nor a
kernel. The only exceptions are the three functions that read `.npy` files. All 618 operations
pass: 91 specifications with twins, 286 compositions, 43 kernels, and the wrappers.

The migration is complete. New operations follow `AGENTS.md`: a specification with a twin when the
fast code differs from a readable definition, otherwise a composition listed in its family's review
file.

## After the migration: specifications apart from their code

**Status:** done on 18 December 2026. Each area with fast code is now split: its specifications,
`@[csimp]` theorems and compositions in `Numeric/NDArray/<Area>.lean`; its twins and buffer kernels
in `Numeric/NDArray/<Area>/Impl.lean`, below, with their longer proofs in
`Numeric/Properties/NDArray/<Area>/Impl.lean`; the helpers both use in `<Area>/Defs.lean`. So an
area's main file reads as NumPy's semantics, and the fast code is one level down. The folder of the
theorems was renamed from `Numeric/Spec/` to `Numeric/Properties/`, so that "specification" names
only the definitions. `lake test` checks the placement (`AGENTS.md`, "Layering"). Declaration
names, theorem statements and the compiled code are unchanged (up to module names in panic
messages); where a twin called its own area's specification, it now calls the twin, or a
computable copy listed as a kernel (`diffIterImpl`).

## Phases

0. **Infrastructure and pilot.** The pairwise sum (in progress on branch `pairwise-sum`), then one
   gather (`permuteDims`, `transpose`), one scatter (`setIndex`) and one lane operation (`sortBy`).
   `NumericTests/SpecCoverage.lean` gains a level for operations with a `@[csimp]` twin (from
   `Lean.Compiler.CSimp`'s environment extension). Exit: the four questions answered in
   `AGENTS.md`, benchmarks unchanged. Done on branch `csimp-pilot`, except the pairwise sum
   (see "Phase 0: what the pilot settled").
1. **The six families,** one agent each, in parallel, in their own worktrees (the modules are
   disjoint): gathers and layout; zips, maps and broadcasting; reductions and scans; indexing and
   assignment; order, sets, search and histograms; linear algebra and creation. Each family ends
   with `lake build --wfail`, `lake test`, the differential tests and a benchmark comparison.
2. **Review of the 271 short compositions:** each either reads as a specification over specified
   operations, or gets a twin (fast paths, index arithmetic). The review records its verdict as a
   list in `NumericTests/SpecCoverage.lean`.
3. **Close.** `lake test` fails on an operation that is neither a wrapper, a reviewed composition,
   nor a specification with a twin. `PLAN.md`, `COVERAGE.md` and `AGENTS.md` describe the result;
   NumericTheory is rebuilt against it (no change expected).

## Size

About 126 twins of 10 to 25 lines each, so 1,500 to 3,000 lines, plus the review and the
infrastructure. The pilot runs alone; the six families then run in one parallel round, merged
family by family so that other work is not blocked for long.

## Risks

| Risk | Sign | Response |
|---|---|---|
| The layering forces large file moves | The pilot's module structure | Decided on four operations: kernels with long proofs get a module pair below the code module, moved unchanged |
| A `@[csimp]` does not fire in some compiled caller | Compile error on the `noncomputable` specification | Import the `@[csimp]` module there; never make the specification computable |
| Slower code | `bench.py`, the IR of hot loops | Twins keep today's code unchanged; fix before merging the family |
| Specifications too slow for `decide` | `NumericTests/Decide.lean` times out | Simplify the specification, keeping it equal to the twin |
| A specification does not reduce in the kernel | `decide +kernel` is stuck in `NumericTests/Decide.lean` | Expose what it uses; replace well-founded recursion, `Nat.fold` and `List.mergeSort` by structural forms |
| Floating-point order differs between specification and twin | The `@[csimp]` proof fails | The specification states the twin's order (pairwise sums, row-major folds) |

## Appendix: the twins to write

Numbers in parentheses are the current definition's length in lines.

**Gathers and layout** (32): `argwhereBy` (10), `arraySplit?` (14), `concat?` (13), `concat` (9), `diagLast` (14), `diagMatrixAux` (14), `diagonal?` (35), `gatherAffineRows` (31), `gatherAffine` (10), `gatherAxisAux` (19), `gatherAxis` (9), `gatherMid` (8), `lexsort?` (10), `moveaxes?` (10), `outerWith` (9), `pad?` (11), `padFrom` (9), `permuteDims` (11), `piecesBetween` (10), `repeat?` (21), `repeatBy` (9), `reshape` (6), `roll?` (20), `rollAxisBy` (9), `rollSlabs` (5), `select` (10), `squeeze?` (17), `stack?` (12), `stack` (9), `tile?` (10), `tile` (10), `trimZeros?` (14).

**Zips, maps and broadcasting** (16): `diffStep` (19), `diffWith?` (17), `full` (5), `mapSame` (6), `map` (5), `ofArray` (5), `ofFn` (5), `zipWith3Gen` (10), `zipWith3Rows` (22), `zipWithIntoLeft` (26), `zipWithIntoRight` (26), `zipWithRows` (21), `zipWithSameShapeSame` (8), `zipWithSameShape` (6), `zipWithSame` (12), `zipWith` (13).

**Reductions and scans** (14): `cumulative?` (9), `cumulative` (29), `mapInPlace` (6), `meanBlock` (7), `reduceArg?` (9), `reduceArgBest?` (20), `reduceArgBlock` (13), `reduceBlockWith` (15), `reduceFoldFirstNonempty?` (10), `reduceFoldFirst` (16), `reduceFold` (17), `reduceNonempty?` (10), `reduce` (10), `varMask` (16).

**Indexing and assignment** (25): `deleteTarget` (9), `fillIndexArray?` (10), `indexArraysCore?` (28), `insert?` (33), `maskIndex?` (10), `maskIndexBy` (11), `place?` (9), `put?` (12), `scatterAxis` (18), `scatterBlocks` (14), `scatterIndex` (23), `scatterMask` (9), `setFlat` (5), `setIndex?` (22), `setIndexArray?` (18), `setIndexArray` (19), `setIndex` (19), `setMask?` (28), `setMaskBy` (16), `take?` (18), `takeAlongAxis?` (20), `takeAlongAxis` (20), `takeAlongSame` (10), `takeAxes?` (18), `takeAxes` (21).

**Order, sets, search, histograms** (21): `argsort?` (17), `argsortBy` (8), `bincountWeights?` (13), `digitize?` (12), `isinBy` (4), `mapLanes` (14), `nanmedian?` (15), `nanquantile?` (15), `nonzeroBy` (9), `ofArrayLoop` (4), `ofArrayMap` (3), `quantile?` (12), `searchsortedBy` (11), `searchsortedSorterBy?` (28), `sort?` (12), `sortBy` (8), `uniqueCountsBy` (4), `uniqueCounts` (5), `uniqueIndicesBy` (5), `uniqueInverseBy` (5), `uniqueValuesBy` (5).

**Linear algebra and creation** (18): `arange?` (15), `arangeFill` (10), `arangeFloat?` (13), `geomspace?` (14), `kron` (16), `linspaceBuild` (7), `linspace` (15), `matmul?` (15), `matmulCore` (22), `matmulND?` (11), `meshgrid` (12), `spreadAlong` (24), `tensordotAxes?` (23), `tril?` (9), `tril` (12), `triu?` (9), `triu` (12), `vecdotCore?` (32).

