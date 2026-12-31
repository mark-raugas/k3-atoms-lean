module

meta import Lean

/-!
Axiom check for the `K3Atoms` library: prints `#print axioms`-style output for every
declaration defined in a `K3Atoms.*` module, then `OK` or the offending declarations
(those using `sorryAx` or any axiom beyond `propext`, `Classical.choice`, `Quot.sound`).

Run from the project root, after `lake build K3Atoms`:  lake env lean scripts/CheckAxioms.lean

The library is not imported by this file: under the module system an importing module does not
load the proofs of imported theorems. The check instead loads `K3Atoms` with all private data
(`importModules … (level := .private)`, as `lake collect-axioms` does) and walks that
environment.

The axioms are collected with one cache shared by all declarations (`SharedAxioms.collect`
below). Lean's `collectAxioms` computes the same sets but starts from an empty cache on every
call, so since Lean v4.38 each call walks the whole Mathlib dependency closure again (about
0.25 s per declaration, ten minutes for the library).
-/

meta section

open Lean Elab Command

namespace SharedAxioms

/-- State of the walk: final results, and the constants of a dependency cycle in progress. -/
structure State where
  /-- Final axioms (sorted) of every constant whose walk is complete. -/
  seen    : NameMap (Array Name) := {}
  /-- Axioms accumulated for the constant being processed. -/
  axioms  : NameSet := {}
  /-- Visit index of each constant on `stack`. -/
  index   : NameMap Nat := {}
  /-- Visited constants whose dependency cycle is not complete yet, in visit order. -/
  stack   : Array Name := #[]
  /-- Lowest index of a constant on `stack` reached from the current constant. -/
  lowlink : Nat := 0

/-- Collect the axioms reachable from `c` into `State.axioms`, caching final results in
`State.seen`. Dependency cycles (an inductive type and its constructors) are handled as in
Tarjan's strongly connected components algorithm: all constants of a cycle use the same axioms,
cached when the walk returns to the first constant of the cycle. This is the algorithm of Lean's
`Lean.CollectAxioms.collect` (Lean v4.38), with the cache kept across declarations.

An imported declaration whose body is not loaded is represented as an axiom; it is then reported
under its own name and fails the check, so nothing can be silently left out. (The environment
walked is loaded at the private level, so the bodies of all its declarations are present.) -/
partial def collect (env : Environment) (c : Name) : StateM State Unit := do
  let s ← get
  if let some r := s.seen.find? c then
    set { s with axioms := r.foldl (·.insert ·) s.axioms }
    return
  if let some i := s.index.find? c then
    set { s with lowlink := min s.lowlink i }
    return
  let savedAxioms := s.axioms
  let savedLowlink := s.lowlink
  let idx := s.stack.size
  set { s with axioms := {}, lowlink := idx, index := s.index.insert c idx, stack := s.stack.push c }
  let collectExpr (e : Expr) : StateM State Unit := e.getUsedConstants.forM (collect env)
  match env.find? c with
  | some (.axiomInfo v)  =>
      modify fun s => { s with axioms := s.axioms.insert c }
      collectExpr v.type
  | some (.defnInfo v)   => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v)    => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _)   => pure ()
  | some (.ctorInfo v)   => collectExpr v.type
  | some (.recInfo v)    => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (collect env)
  | none                 => pure ()
  let s ← get
  let result := s.axioms.toArray.qsort Name.lt
  if s.lowlink == idx then
    let members := s.stack.extract idx
    set { s with
      seen  := members.foldl (init := s.seen) (·.insert · result)
      index := members.foldl (init := s.index) (·.erase ·)
      stack := s.stack.shrink idx }
  modify fun s => { s with
    axioms  := result.foldl (·.insert ·) savedAxioms
    lowlink := min savedLowlink s.lowlink }

end SharedAxioms

#eval show CommandElabM Unit from do
  let env ← importModules #[{ module := `K3Atoms }] {} (level := .private)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Array Name) := #[]
  let mut count : Nat := 0
  let mut st : SharedAxioms.State := {}
  let mods := env.header.moduleNames
  for h : idx in [0:mods.size] do
    let modName := mods[idx]
    unless (`K3Atoms).isPrefixOf modName do continue
    let some data := env.header.moduleData[idx]? | continue
    let names := data.constNames.qsort (fun a b => a.toString < b.toString)
    for n in names do
      if n.isInternalDetail then continue
      -- equation lemmas Lean generates on demand (`f.eq_def`, `f.eq_1`, `f.match_1.congr_eq_1`):
      -- since Lean v4.37 some are stored in the module that first uses them; skip them so
      -- the count does not depend on how the proofs unfold definitions
      let isEqnLemma := match n with
        | .str _ s => isReservedName env n && s.startsWith "eq_"
        | _ => false
      if isEqnLemma || Meta.isMatcherCore env n.getPrefix then continue
      let some ci := env.find? n | continue
      unless ci.isTheorem || ci.isDefinition do continue
      st := ((SharedAxioms.collect env n).run { st with axioms := {} }).2
      let some axs := st.seen.find? n | throwError "axioms of {n} were not collected"
      count := count + 1
      let axs := axs.qsort (fun a b => a.toString < b.toString)
      logInfo m!"{n}: {axs.toList}"
      let offending := axs.filter fun a => !allowed.contains a
      unless offending.isEmpty do bad := bad.push (n, offending)
  if bad.isEmpty then
    logInfo m!"checked {count} declarations in K3Atoms.*: OK"
  else
    logInfo m!"checked {count} declarations in K3Atoms.*: FAILED"
    for (n, axs) in bad do
      logInfo m!"  {n} uses {axs.toList}"

end
