import SourceAudit
import SourceAudit.Roots
import Lean.Util.CollectAxioms

/-! Audit by defining module, including generated and private names.
A sorted reproducible index is also the reference table for the source ledger. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`LocalError, `SourceAudit] do
    let mut count := 0
    let mut ms := 0
    for m in modules do
      if root.isPrefixOf m then
        ms := ms + 1
    for (name, info) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      let some m := modules[idx.toNat]? | continue
      unless root.isPrefixOf m do continue
      count := count + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {name}"
      IO.println s!"{name} {m} {info.isTheorem}"
    if count == 0 || ms == 0 then
      throwError "No declarations or modules found for {root}"
    IO.println s!"# {root} {ms} modules {count} declarations passed"
