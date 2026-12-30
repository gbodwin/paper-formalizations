import Terminals56
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project : Array Name := #[`Detour43,`Terminals56]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut localCount : Nat := 0
  let mut checked : NameSet := {}
  for m in project do
    unless modules.contains m do throwError "Missing import {m}"
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    unless project.contains m do continue
    count := count+1
    if project.contains m then
      localCount := localCount+1
    checked := checked.insert m
    for a in ← Lean.collectAxioms name do
      unless allowed.contains a do throwError "Disallowed axiom {a} in {name}"
  unless count == localCount && localCount > 0 do throwError "Incomplete audit {count}"
  logInfo m!"Recursive audit passed for {count} declarations, {localCount} new, {project.size} proof modules including import-only roots. Allowed {allowed}."
#print axioms Terminals56.choose_sets
#print axioms Detour43.compress
