import Order58
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project : Array Name := #[ `Clock58,`Corridor58,`Stamp58,`Inside58,`Position58,`Path58,`Lift58,`Order58]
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
#print axioms Tower.determined
#print axioms Tower.canonicalPut
#print axioms Tower.propagate
#print axioms Tower.standard
#print axioms Tower.cellTrace
#print axioms Tower.pinTime
#print axioms Tower.rigidStep
#print axioms Tower.uniqueBase
#print axioms Tower.liftTime
#print axioms Tower.liftFollows
#print axioms Tower.promoteOrdered
