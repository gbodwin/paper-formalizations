import Density
import Lean.Util.CollectAxioms
/- Traverse kernel declaration types and proof bodies within the project.
The aggregate Audit.lean independently checks imported axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let internal := fun n => match env.getModuleIdxFor? n with
    | some i => let m := mods[i.toNat]!
                #[`VeryFaulty,`Auxiliary,`Ledger,`Detour,`Conclusions,`Ties,`Obstacle,`Density].any (·.isPrefixOf m)
    | none => (`Review).isPrefixOf n
  let probes : Array (Name × Array Name) := #[
    (`VeryFaulty.Unit.Density.sequenceLoss, #[
      `VeryFaulty.Unit.Density.active,`VeryFaulty.Unit.Density.fixed,
      `VeryFaulty.Unit.Density.loss,`VeryFaulty.Unit.Density.productBound,
      `VeryFaulty.Unit.Density.rigid,`VeryFaulty.Unit.Density.eliminate,
      `VeryFaulty.Unit.Density.density,`VeryFaulty.Unit.Density.prune,
      `VeryFaulty.Unit.AB.layered,`VeryFaulty.Unit.AB.rates]),
    (`VeryFaulty.Unit.Density.Scalar.encoded, #[
      `VeryFaulty.Unit.Density.Scalar.scalarBound,
      `VeryFaulty.Unit.Density.Scalar.digit,
      `VeryFaulty.Unit.Density.Scalar.massClone,
      `VeryFaulty.Unit.Density.Scalar.recover_digits,
      `VeryFaulty.Unit.Density.Scalar.noOverflow,
      `VeryFaulty.Unit.Density.rigid,`VeryFaulty.Unit.Density.density,
      `VeryFaulty.Unit.Density.loss])]
  for (root, required) in probes do
    let mut seen : NameSet := {}
    let mut todo := [root]
    let mut count : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n || !internal n then continue
      seen := seen.insert n
      count := count+1
      let some info := env.checked.get.find? n | throwError "Unknown kernel entry {n}"
      for f in info.type.getUsedConstants do todo := f :: todo
      let body := match info with
        | .defnInfo d => d.value.getUsedConstants
        | .thmInfo t => t.value.getUsedConstants
        | .opaqueInfo o => o.value.getUsedConstants
        | .inductInfo i => i.ctors.toArray
        | _ => #[]
      for f in body do todo := f :: todo
      if (`VeryFaulty.Diagnostics).isPrefixOf n || (`VeryFaulty.Unit.Subdivision).isPrefixOf n ||
          n == `VeryFaulty.Unit.selection36 then
        throwError "Unexpected dependency of {root} on {n}"
      if #[`VeryFaulty.Unit.AB.theorem36,`VeryFaulty.Unit.Tracks.G,`VeryFaulty.Unit.Tracks.code,
          `VeryFaulty.Unit.OracleFamily.theorem36,`VeryFaulty.Unit.OracleFamily.concrete,
          `VeryFaulty.Unit.OracleFamily.from_tracks].contains n then
        throwError "Used separate construction {n}"
    for n in required do
      unless seen.contains n do throwError "Missing dependency of {root} on {n}"
    let axioms ← Lean.collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "Unexpected dependency in {root}"
    logInfo m!"{root} visits {count} project declarations, required {required}, axioms {axioms}"
