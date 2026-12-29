import Unlayered
open Lean in
run_cmd do
  let env ← getEnv
  let names := env.allImportedModuleNames
  let mut total : Nat := 0
  let mut omitted : Nat := 0
  for (n, d) in env.constants.toList do
    if let some k := env.getModuleIdxFor? n then
      if (`Unlayered).isPrefixOf names[k.toNat]! then
        total := total + 1
        if d.isUnsafe || d.isPartial then
          omitted := omitted + 1
          logInfo m!"Filtered by kernel replay {n} unsafe={d.isUnsafe} partial={d.isPartial} theorem={d.isTheorem}"
  logInfo m!"{total} local constants, {omitted} filtered by unsafe or partial status"
