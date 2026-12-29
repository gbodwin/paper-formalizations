import RawDiagnostic
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    if mods[i.toNat]? != some `RawDiagnostic then continue
    if info.isUnsafe then throwError "Unsafe {name}"
    if let .axiomInfo _ := info then throwError "Axiom {name}"
    for a in ← collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unexpected dependency {a}"
    n := n+1
  unless n > 0 do throwError "Missing diagnostic"
  logInfo m!"Audited {n} isolated diagnostic declarations."

