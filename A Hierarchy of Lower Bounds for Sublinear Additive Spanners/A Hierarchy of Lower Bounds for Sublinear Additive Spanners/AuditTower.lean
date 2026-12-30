import Excursion
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project : Array Name := #[ `Cut56,`Sides56,`Select56,`Cover56,`Base57,`Actual56,`Skeleton,`WireGap,`Switch,`Height,`Traverse,`Selective,`Amplify,`Repeat,`Iteration,`Starts,`Excursion]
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
#print axioms Terminal.actual
#print axioms Tower.detour
#print axioms Tower.grow
#print axioms Tower.scale
#print axioms Tower.first
#print axioms Tower.biclique
#print axioms Tower.excursion
