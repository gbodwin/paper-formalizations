import SampledRate
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    if mods[i.toNat]? != some `SampledRate then continue
    if info.isUnsafe then throwError "Unsafe {name}"
    if let .axiomInfo _ := info then throwError "Axiom {name}"
    for a in ← collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unexpected dependency {a}"
    n := n+1
  let some t := env.find? `PathDiscrepancy.Grid.Dyadic.Net.selected_rate | throwError "Missing rate"
  let refs := t.getUsedConstantsAsSet
  for r in #[`PathDiscrepancy.Grid.Dyadic.Net.exact_induced,
    `PathDiscrepancy.Grid.Dyadic.Induced.selected_max, `PathDiscrepancy.LarsenTrace] do
    unless refs.contains r do throwError "Missing {r}"
  if mods.contains `RawDiagnostic then throwError "Unexpected diagnostic import"
  logInfo m!"Audited {n} selected rate declarations. No diagnostic import."
#check PathDiscrepancy.Grid.Dyadic.Net.selected_rate
