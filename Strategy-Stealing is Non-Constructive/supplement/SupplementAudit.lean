import RoleChoice
import Branches
import OneCopy
import ShortWitness
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.allImportedModuleNames
  let ok : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`RoleChoice,`Branches,`OneCopy,`ShortWitness]
  let mut counts : Array Nat := Array.replicate modules.size 0
  let mut total : Nat := 0
  let mut seen : Array Name := #[]
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := names[idx.toNat]? | continue
    let some i := modules.idxOf? mod | continue
    if ci.isUnsafe then throwError "Unsafe declaration {name}"
    if ci.isAxiom then throwError "New axiom {name}"
    counts := counts.modify i (·+1)
    total := total + 1
    for ax in (← collectAxioms name) do
      unless ok.contains ax do throwError "Forbidden axiom {ax} in {name}"
      unless seen.contains ax do seen := seen.push ax
  for mod in modules, count in counts do
    unless count > 0 do throwError "No declarations from {mod}"
    logInfo m!"{mod} {count}"
  logInfo m!"All {total} project declarations passed. Recursive axioms {seen}"

#check Steal.Role.exact_answer
#print axioms Steal.Role.exact_answer
#check Steal.Role.sharp
#print axioms Steal.Role.sharp
#check Steal.Role.decode
#print axioms Steal.Role.decode
#check Steal.Role.no_second
#print axioms Steal.Role.no_second
#check Steal.Role.repair
#print axioms Steal.Role.repair
#check Steal.Role.obstruction
#print axioms Steal.Role.obstruction
#check Steal.Role.nodes_choice
#print axioms Steal.Role.nodes_choice
#check Steal.OneCopy.dual
#print axioms Steal.OneCopy.dual
#check Steal.OneCopy.tokenHex
#print axioms Steal.OneCopy.tokenHex
#check Steal.OneCopy.both
#print axioms Steal.OneCopy.both
#check Steal.OneCopy.ambiguity
#print axioms Steal.OneCopy.ambiguity
#check Steal.Order.branches
#print axioms Steal.Order.branches
#check Steal.Chomp.figure4
#print axioms Steal.Chomp.figure4
#check Steal.Short.output_length
#print axioms Steal.Short.output_length
#check Steal.Short.consequence
#print axioms Steal.Short.consequence
#check Steal.Short.maker
#print axioms Steal.Short.maker
#check Steal.Short.order
#print axioms Steal.Short.order
#check Steal.Short.obstruction
#print axioms Steal.Short.obstruction
