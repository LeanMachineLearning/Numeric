/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Every operation has a specification

The array operations are the public definitions of the code modules (`Numeric.*` outside
`Numeric.Spec`) whose result type mentions `NDArray` or `AnyNDArray`. For each of them this file
finds the theorems whose statement mentions it, and sorts it into one of three levels:

* `entries`: a theorem gives entries of its result (its statement uses `getElem`);
* `stated`: theorems mention it, but none gives entries (equations with other operations, success
  conditions, shapes);
* `none`: no theorem mentions it.

`#spec_coverage` prints the operations of the two lower levels. The check below fails when an
operation has no theorem at all and is not in `noTheoremExceptions`.
-/

open Lean Elab Command Meta

namespace NumericTests.SpecCoverage

/-- The array types: an operation's result type mentions one of them. -/
def arrayTypes : List Name := [``Numeric.NDArray, ``Numeric.AnyNDArray]

/-- The conclusion of a type, after its binders. -/
def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

/-- The module that declares a constant. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Whether a module is a code module of the library, not a properties module. -/
def isCodeModule (m : Name) : Bool :=
  (`Numeric).isPrefixOf m && !(`Numeric.Spec).isPrefixOf m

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

/-- For each constant, the library theorems whose statement mentions it, and whether one of them
uses `getElem`. -/
def theoremsMentioning (env : Environment) : Std.HashMap Name (Nat × Bool) := Id.run do
  let mut m : Std.HashMap Name (Nat × Bool) := {}
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    if isPrivateName n then continue
    unless isLibraryModule (moduleOf env n) do continue
    let used := ci.type.getUsedConstants
    let entries := used.contains ``GetElem.getElem
    for c in used do
      let (k, e) := m.getD c (0, false)
      m := m.insert c (k + 1, e || entries)
  return m

/-- Operations with no theorem, accepted. Every entry says why. -/
def noTheoremExceptions : List Name := [
  -- Reading `.npy` files: input and output, checked by the differential tests, which read and
  -- write every array they compare.
  ``Numeric.Npy.decode, ``Numeric.AnyNDArray.load, ``Numeric.NDArray.load]

/-- The operations without theorems giving entries, with their level. -/
def report (env : Environment) : Array (Name × String) := Id.run do
  let thms := theoremsMentioning env
  let mut out := #[]
  for op in operations env do
    match thms.get? op with
    | none => out := out.push (op, "none")
    | some (_, false) => out := out.push (op, "stated")
    | some (_, true) => pure ()
  return out

/-- Prints the operations whose specification does not give entries, and fails if one has no
theorem and is not an accepted exception. -/
elab "#spec_coverage" : command => do
  let env ← getEnv
  let ops := operations env
  let r := report env
  let none := r.filter (·.2 == "none")
  let stated := r.filter (·.2 == "stated")
  logInfo m!"{ops.size} operations; {ops.size - r.size} with entry theorems, {stated.size} stated \
    otherwise, {none.size} without theorems.\n\nStated otherwise:\n{
    "\n".intercalate (stated.toList.map (·.1.toString))}\n\nWithout theorems:\n{
    "\n".intercalate (none.toList.map (·.1.toString))}"
  let bad := none.filter (fun (n, _) => !noTheoremExceptions.contains n)
  unless bad.isEmpty do
    throwError m!"operations without any theorem: {bad.toList.map (·.1)}"

end NumericTests.SpecCoverage

#spec_coverage
