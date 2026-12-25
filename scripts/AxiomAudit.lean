import Lean
import StringTheoryFoundation
import DualScaleM24Formalization
import DoubleFieldTheory

/-!
Exhaustive axiom audit. Run with `lake env lean scripts/AxiomAudit.lean`.

For every theorem declared in a module of the three libraries, collect the axioms its
proof depends on. The run fails (non-zero exit) if any theorem uses an axiom outside
`propext`, `Classical.choice`, `Quot.sound` — in particular `sorryAx`.
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def libRoots : List Name :=
  [`StringTheoryFoundation, `DualScaleM24Formalization, `DoubleFieldTheory]

elab "#axiom_audit" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut total : Nat := 0
  let mut noAx : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  let mut userAxioms : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    unless libRoots.any (fun r => r.isPrefixOf m) do continue
    if let .axiomInfo _ := ci then userAxioms := userAxioms.push n
    let .thmInfo _ := ci | continue
    if n.isInternal then continue
    total := total + 1
    let axs ← liftCoreM (collectAxioms n)
    if axs.isEmpty then noAx := noAx + 1
    for a in axs do used := used.insert a
    let extra := axs.filter (fun a => !allowedAxioms.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  logInfo m!"AXIOM_AUDIT theorems={total} axiom_free={noAx} axioms_used={used.toList} declared_axioms={userAxioms} violations={bad.size}"
  unless userAxioms.isEmpty do
    throwError "axioms declared in the libraries: {userAxioms}"
  unless bad.isEmpty do
    throwError "theorems using non-standard axioms: {bad}"

#axiom_audit
