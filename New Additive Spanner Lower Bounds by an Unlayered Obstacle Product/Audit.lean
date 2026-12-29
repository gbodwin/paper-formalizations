import Unlayered
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  for (name, decl) in env.constants.toList do
    if let some i := env.getModuleIdxFor? name then
      let mod := names[i.toNat]!
      if (`Unlayered).isPrefixOf mod then
        total := total + 1
        let axs ← Lean.collectAxioms name
        for ax in axs do
          unless allowed.contains ax do
            throwError "Forbidden dependency {ax} in {name}"
        if decl.isTheorem then
          thms := thms + 1
          logInfo m!"{mod}  {name}  {axs}"
  if thms == 0 then throwError "Empty audit"
  logInfo m!"Passed {total} declarations including {thms} theorem declarations"
