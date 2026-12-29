import Unlayered
import Lean.Util.FoldConsts

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let localModule := fun n => (env.getModuleIdxFor? n).map fun k => modules[k.toNat]!
  let mut lines := #[]
  for (n, d) in env.constants.toList do
    if let some m := localModule n then
      if (`Unlayered).isPrefixOf m then
        let mut refs := #[]
        for dep in d.getUsedConstantsAsSet do
          if let some s := localModule dep then
            if (`Unlayered).isPrefixOf s then
              refs := refs.push dep.toString
        lines := lines.push (String.intercalate "\t" (m.toString :: n.toString :: (refs.qsort (· < ·)).toList))
  IO.FS.writeFile "evidence/dependencies.tsv" (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
