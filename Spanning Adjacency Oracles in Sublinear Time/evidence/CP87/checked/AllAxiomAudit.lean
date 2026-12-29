import Review87.Average
import Review87.Centers
import Review87.Proposal
import Review87.Saturation
import Review87.Saved
import Review87.Scales
import Review87.Trees
import Lean.Util.CollectAxioms

/- Check all declarations by defining module. Private and generated declarations
   count even when the declaration name has a different namespace. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some mod := modules[idx.toNat]? then
        if (`Review87).isPrefixOf mod then
          count := count + 1
          seen := seen.insert mod
          for ax in ← Lean.collectAxioms name do
            unless allowed.contains ax do
              throwError "Dependency {ax} in {name} from {mod} is outside the permitted set"
  if count == 0 then throwError "No paper declarations were audited"
  for mod in seen.toList do
    logInfo m!"Checked declarations from {mod}"
  logInfo m!"Recursive axiom check passed for {count} declarations in {seen.size} modules"

