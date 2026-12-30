import Marked59
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project : Array Name := #[ `Disjoint59,`Masks59,`Child59,`Label59,`Private59,`Equiv59,`Stage59,`Marked59]
  let mut count : Nat := 0
  let mut found : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    unless project.contains m do continue
    count := count + 1
    found := found.insert m
    for a in ← Lean.collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unapproved {a} in {name}"
  for n in project do
    unless found.contains n do throwError "Missing module {n}"
  logInfo m!"Recursive audit passed for {count} declarations in {project.size} modules"
#print axioms Tower.permitted
#print axioms Tower.matchStep
#print axioms Tower.labelled
#print axioms Tower.matchDirect
#print axioms Tower.privateStep
#print axioms Tower.pathCell
#print axioms Tower.onePath
#print axioms Tower.fromBiclique
#print axioms Tower.replaceMatch
#print axioms Tower.criticalIff
#print axioms Tower.exactSplit
#print axioms Tower.markedHost
