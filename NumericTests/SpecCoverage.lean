/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean
import NumericTests.SpecReview.Gathers
import NumericTests.SpecReview.Zips
import NumericTests.SpecReview.Reductions
import NumericTests.SpecReview.Indexing
import NumericTests.SpecReview.Order
import NumericTests.SpecReview.Linalg

/-!
# Every operation has a specification

The array operations are the public definitions of the code modules (`Numeric.*` outside
`Numeric.Properties`) whose result type mentions `NDArray` or `AnyNDArray`. For each of them this file
finds the theorems whose statement mentions it, and sorts it into one of three levels:

* `entries`: a theorem gives entries of its result (its statement uses `getElem`);
* `reduced`: a theorem equates it (`op … = rhs`, or `↔`) with an expression of operations of these
  two levels, possibly under hypotheses about them (`f! = r` when `f? = some r`), so that its
  entries follow;
* `stated`: theorems mention it, but none of the above (success conditions, shapes, …);
* `none`: no theorem mentions it.

Independently of these levels, an operation may be a specification with a `@[csimp]` twin: a
`@[csimp]` theorem `@foo = @fooImpl` of the library makes compiled code run `fooImpl` wherever it
calls `foo`. `#spec_coverage` reads these theorems from the compiler's environment extension
(`Lean.Compiler.CSimp.ext`), counts and lists them. The twin `fooImpl` counts as equal to `foo`,
by the `@[csimp]` theorem read from right to left.

`#spec_coverage` prints the operations of the two lower levels and those with a `@[csimp]` twin.
The check below fails when an operation has no theorem at all and is not in `noTheoremExceptions`.
-/

open Lean Elab Command Meta

namespace NumericTests.SpecCoverage

/-- The array types: an operation's result type mentions one of them. -/
def arrayTypes : List Name := [``Numeric.NDArray, ``Numeric.AnyNDArray]

/-- The conclusion of a type, after its binders. -/
def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

/-- The constants of the binder types of a type: its hypotheses. -/
def hypothesisConstants : Expr → Array Name
  | .forallE _ t b _ => t.getUsedConstants ++ hypothesisConstants b
  | _ => #[]

/-- The module that declares a constant. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Whether a module is a code module of the library, not a properties module. -/
def isCodeModule (m : Name) : Bool :=
  (`Numeric).isPrefixOf m && !(`Numeric.Properties).isPrefixOf m

/-- Whether a module belongs to the library. -/
def isLibraryModule (m : Name) : Bool := (`Numeric).isPrefixOf m

/-- Names that are not operations: compiler and elaborator auxiliaries, private names. -/
def isAuxiliary (env : Environment) (n : Name) : Bool :=
  isPrivateName n || n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n ||
    isMatcherCore env n || (n.toString.splitOn "match_").length > 1 ||
    (n.toString.splitOn "proof_").length > 1

/-- The array operations of the code modules. -/
def operations (env : Environment) : Array Name := Id.run do
  let mut ops := #[]
  for (n, ci) in env.constants.toList do
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if isAuxiliary env n then continue
    if isInstanceCore env n then continue
    -- Structure fields are specified by their structure's laws (e.g. `LawfulHasDType`).
    if env.isProjectionFn n then continue
    unless isCodeModule (moduleOf env n) do continue
    let c := conclusion ci.type
    if c.getUsedConstants.any (arrayTypes.contains ·) then ops := ops.push n
  return ops.qsort (·.toString < ·.toString)

/-- What the library's theorems say about each constant: how many theorems mention it, whether one
of them uses `getElem` (it gives entries), and the constants of the right-hand sides of the
equations whose left-hand side applies it. -/
structure Facts where
  /-- The number of theorems whose statement mentions the constant. -/
  count : Nat := 0
  /-- Whether one of them uses `getElem`. -/
  entries : Bool := false
  /-- The constants of the right-hand sides and of the hypotheses of the equations `c … = rhs` (or
  `↔`): `f! = r` under `f? = some r` reduces `f!` to `f?`. -/
  reducesTo : Array Name := #[]

/-- The facts of the library's theorems about each constant. -/
def facts (env : Environment) : Std.HashMap Name Facts := Id.run do
  let mut m : Std.HashMap Name Facts := {}
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    if isPrivateName n then continue
    unless isLibraryModule (moduleOf env n) do continue
    let used := ci.type.getUsedConstants
    let entries := used.contains ``GetElem.getElem
    for c in used do
      let f := m.getD c {}
      m := m.insert c { f with count := f.count + 1, entries := f.entries || entries }
    let concl := conclusion ci.type
    let sides? : Option (Expr × Expr) :=
      if concl.isAppOfArity ``Eq 3 then some (concl.appFn!.appArg!, concl.appArg!)
      else if concl.isAppOfArity ``Iff 2 then some (concl.appFn!.appArg!, concl.appArg!)
      else none
    if let some (lhs, rhs) := sides? then
      if let .const c _ := lhs.getAppFn then
        let f := m.getD c {}
        m := m.insert c { f with
          reducesTo := f.reducesTo ++ rhs.getUsedConstants ++ hypothesisConstants ci.type }
  return m

/-- The `@[csimp]` theorems of the library, `@foo = @fooImpl`: the specification `foo`, its twin
`fooImpl`, and the theorem, sorted by the name of the specification. -/
def csimpTwins (env : Environment) : Array Compiler.CSimp.Entry :=
  let entries := (Compiler.CSimp.ext.getState env).map.toList.filterMap fun (_, e) =>
    if isLibraryModule (moduleOf env e.thmName) then some e else none
  entries.toArray.qsort (·.fromDeclName.toString < ·.fromDeclName.toString)

/-- The level of an operation's specification. -/
inductive Level where
  /-- A theorem gives the entries of its result. -/
  | entries
  /-- A theorem equates it with an expression of operations specified by entries. -/
  | reduced
  /-- Theorems mention it, but none of the above. -/
  | stated
  /-- No theorem mentions it. -/
  | none
  deriving BEq, Repr

/-- The level of every operation: `entries` and `reduced` are closed under reduction. -/
def levels (env : Environment) : Array (Name × Level) := Id.run do
  let ops := operations env
  let mut fs := facts env
  -- A twin is equal to its specification: the `@[csimp]` theorem read from right to left.
  for e in csimpTwins env do
    let f := fs.getD e.toDeclName {}
    fs := fs.insert e.toDeclName { f with reducesTo := f.reducesTo.push e.fromDeclName }
  let mut covered : Std.HashSet Name := {}
  for op in ops do
    if (fs.getD op {}).entries then covered := covered.insert op
  let mut changed := true
  while changed do
    changed := false
    for op in ops do
      if covered.contains op then continue
      let f := fs.getD op {}
      if f.reducesTo.any (fun c => c != op && covered.contains c) then
        covered := covered.insert op
        changed := true
  return ops.map fun op =>
    let f := fs.getD op {}
    if f.entries then (op, .entries)
    else if covered.contains op then (op, .reduced)
    else if f.count > 0 then (op, .stated)
    else (op, .none)

/-- Operations with no theorem, accepted. Every entry says why. -/
def noTheoremExceptions : List Name := [
  -- Reading `.npy` files: input and output, checked by the differential tests, which read and
  -- write every array they compare.
  ``Numeric.Npy.decode, ``Numeric.AnyNDArray.load, ``Numeric.NDArray.load,
  -- Kernels used by one operation each, and specified through it: `gatherAxis`, `maskIndex` and
  -- `take` unfold them in their proofs.
  ``Numeric.NDArray.gatherAxisAux, ``Numeric.NDArray.maskIndexBy, ``Numeric.NDArray.takeBy]

/-! ### The review of every operation

`PLAN-specs-as-definitions.md` makes each array operation one of: a wrapper (an `!` version or an
`AnyNDArray` dispatcher), a specification with a `@[csimp]` twin, a twin, a composition built on
specifications, or a kernel used only inside twins. `NumericTests/SpecReview/*.lean` list the
compositions and the kernels by family. The gate fails on an operation in none of these groups,
on a listed composition that calls a twin or a kernel, and on a listed kernel called by a
definition that is not a twin or another kernel. -/

/-- The compositions of the six families: built only from specifications and plain logic. -/
def reviewedCompositions : List Name :=
  SpecReview.Gathers.compositions ++ SpecReview.Zips.compositions ++
    SpecReview.Reductions.compositions ++ SpecReview.Indexing.compositions ++
    SpecReview.Order.compositions ++ SpecReview.Linalg.compositions

/-- The kernels of the six families: buffer code used only inside twins. -/
def reviewedKernels : List Name :=
  SpecReview.Gathers.kernels ++ SpecReview.Zips.kernels ++ SpecReview.Reductions.kernels ++
    SpecReview.Indexing.kernels ++ SpecReview.Order.kernels ++ SpecReview.Linalg.kernels

/-- Operations outside the groups. Every entry says why. -/
def gateExceptions : List Name := [
  -- Reading `.npy` files: input and output, checked by every differential test.
  ``Numeric.Npy.decode, ``Numeric.AnyNDArray.load, ``Numeric.NDArray.load]

/-- A wrapper: an `!` version, which panics where its `?` version fails, or an `AnyNDArray`
dispatcher, which runs the typed operation of the data type. -/
def isWrapper (n : Name) : Bool := n.toString.endsWith "!" || (`Numeric.AnyNDArray).isPrefixOf n

/-- The value of a definition, if it has one. -/
def valueConstants (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some ci => (ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
  | none => #[]

/-- The constants a definition uses, through the auxiliary definitions Lean generates for it
(matchers, `_proof_`, …), which are part of it. -/
partial def usedThroughAux (env : Environment) (n : Name) (seen : Std.HashSet Name := {}) :
    Std.HashSet Name := Id.run do
  let mut out := seen
  for c in valueConstants env n do
    if out.contains c then continue
    out := out.insert c
    if isAuxiliary env c && isLibraryModule (moduleOf env c) then
      out := usedThroughAux env c out
  return out

/-- A module of fast code: `Numeric/NDArray/<Area>/Impl.lean`, below the area's specifications. -/
def isImplModule (m : Name) : Bool := m.getString! == "Impl"

/-- A module where twins and kernels may live: an `Impl` module, or a buffer kernel module under
`Numeric/Storage/`. -/
def isFastCodeModule (m : Name) : Bool := isImplModule m || (`Numeric.Storage).isPrefixOf m

/-- The problems the gate finds: operations in no group, compositions calling a twin or a kernel,
kernels called outside twins and kernels. -/
def gateProblems (env : Environment) : Array String := Id.run do
  let twins := csimpTwins env
  let specs : Std.HashSet Name := twins.foldl (·.insert ·.fromDeclName) {}
  let impls : Std.HashSet Name := twins.foldl (·.insert ·.toDeclName) {}
  let comps : Std.HashSet Name := reviewedCompositions.foldl (·.insert ·) {}
  let kernels : Std.HashSet Name := reviewedKernels.foldl (·.insert ·) {}
  let mut out := #[]
  for op in operations env do
    unless isWrapper op || specs.contains op || impls.contains op || comps.contains op ||
        kernels.contains op || gateExceptions.contains op do
      out := out.push s!"{op}: not reviewed (a wrapper, a specification with a twin, a twin, \
        or listed in NumericTests/SpecReview)"
  for c in reviewedCompositions do
    let bad := (usedThroughAux env c).toArray.filter fun d => impls.contains d || kernels.contains d
    unless bad.isEmpty do
      out := out.push s!"{c}: a reviewed composition that calls {bad.toList}"
  -- Every definition of the code modules that calls a kernel is a twin or a kernel.
  for (n, ci) in env.constants.toList do
    unless ci matches .defnInfo _ do continue
    unless isCodeModule (moduleOf env n) do continue
    if isAuxiliary env n then continue
    if impls.contains n || kernels.contains n then continue
    let bad := (usedThroughAux env n).toArray.filter kernels.contains
    unless bad.isEmpty do
      out := out.push s!"{n}: calls the kernels {bad.toList}, but is neither a twin nor a kernel"
  -- Twins and kernels live in the fast-code modules; specifications and compositions do not.
  for op in impls.toArray ++ kernels.toArray do
    unless isFastCodeModule (moduleOf env op) do
      out := out.push s!"{op}: a twin or a kernel outside an `Impl` or `Numeric.Storage` module \
        ({moduleOf env op})"
  for op in specs.toArray ++ comps.toArray do
    if isImplModule (moduleOf env op) then
      out := out.push s!"{op}: a specification or a composition inside {moduleOf env op}"
  return out.qsort (· < ·)

/-- Prints the operations whose specification gives no entries, directly or by reduction, and fails
if one has no theorem and is not an accepted exception. -/
elab "#spec_coverage" : command => do
  let env ← getEnv
  let ls := levels env
  let names (l : Level) := (ls.filter (·.2 == l)).map (·.1)
  let line (ns : Array Name) := "\n".intercalate (ns.toList.map toString)
  let twins := csimpTwins env
  let twinLine := "\n".intercalate <| twins.toList.map fun e =>
    s!"{e.fromDeclName} ↦ {e.toDeclName} ({e.thmName})"
  logInfo m!"{ls.size} operations: {(names .entries).size} with entry theorems, \
    {(names .reduced).size} equal to expressions of those, {(names .stated).size} stated \
    otherwise, {(names .none).size} without theorems. {twins.size} specifications have a \
    `@[csimp]` twin.\n\nStated otherwise:\n{line (names .stated)}\
    \n\nWithout theorems:\n{line (names .none)}\
    \n\nSpecifications with a `@[csimp]` twin:\n{twinLine}"
  let bad := (names .none).filter (!noTheoremExceptions.contains ·)
  unless bad.isEmpty do
    throwError m!"operations without any theorem: {bad.toList}"
  let problems := gateProblems env
  logInfo m!"Review: {reviewedCompositions.length} compositions and {reviewedKernels.length} \
    kernels listed, {twins.size} specifications with a twin."
  unless problems.isEmpty do
    throwError m!"the review of the operations is incomplete:\n{"\n".intercalate problems.toList}"

end NumericTests.SpecCoverage

#spec_coverage
