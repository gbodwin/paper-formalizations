import Tower5
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project : Array Name := #[ `WireLength,`Through,`Preserve5,`Restricted5,`Host5,`Tower5]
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
#print axioms Tower.inheritGirth
#print axioms Tower.retainOne
#print axioms Tower.restricted
#print axioms Tower.host
#print axioms Tower.raiseModel
#print axioms Tower.fitModel
#print axioms Tower.output
