import Plateau36
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    unless m == `Plateau36 do continue
    count := count + 1
    for a in ← Lean.collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unapproved {a} in {name}"
  unless count > 0 do throwError "Empty audit"
  logInfo m!"Recursive audit passed for {count} declarations"
#print axioms Plateau36.full
#print axioms Plateau36.ordered
