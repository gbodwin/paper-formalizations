import Unlayered
import Lean.Util.FoldConsts

/-! Export the direct project-local dependencies of each declaration.
This report is for navigation. Audit.lean checks transitive axioms independently. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let localModule := fun n => do
    let i ← env.getModuleIdxFor? n
    let m := modules[i.toNat]!
    guard ((`Unlayered).isPrefixOf m)
    return m
  for (name, decl) in env.constants.toList do
    if let some m := localModule name then
      let deps := decl.getUsedConstantsAsSet.toList.filter fun n => (localModule n).isSome
      let labels := deps.map toString |>.mergeSort
      IO.println (String.intercalate "\t" (toString m :: toString name :: labels))
