import Switch
import Lean.Util.CollectAxioms
/- Traverse kernel declaration types and proof bodies within the project.
The aggregate Audit.lean independently checks imported axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let internal := fun n => match env.getModuleIdxFor? n with
    | some i => let m := mods[i.toNat]!
                #[`VeryFaulty,`Auxiliary,`Ledger,`Detour,`Conclusions,`Ties,`Obstacle,`Density,`Switch].any (·.isPrefixOf m)
    | none => (`Review).isPrefixOf n
  let probes : Array (Name × Array Name) := #[
    (`VeryFaulty.Unit.Switch.lemmaB8, #[
      `VeryFaulty.Unit.Switch.near,`VeryFaulty.Unit.Switch.identity,
      `VeryFaulty.Unit.Switch.realizeLarge,`VeryFaulty.Unit.Switch.construct,
      `VeryFaulty.Unit.Switch.expandedBudget,`VeryFaulty.Unit.Switch.splitBox,
      `VeryFaulty.Unit.Switch.Bypass.code,`VeryFaulty.Unit.Switch.Bypass.path,
      `VeryFaulty.Unit.Switch.force,`VeryFaulty.Unit.Switch.Gate.bound,
      `VeryFaulty.Unit.Switch.Shell.bound,`VeryFaulty.Unit.Switch.many_fixed,
      `VeryFaulty.Unit.Switch.Fixed.prune,`VeryFaulty.Unit.Switch.code,
      `VeryFaulty.Unit.Matching.build,`VeryFaulty.Unit.AB.sphere,`VeryFaulty.Unit.AB.layered,
      `VeryFaulty.Unit.AB.disjoint,`VeryFaulty.Unit.AB.repaired,`VeryFaulty.Unit.AB.survives,
      `VeryFaulty.Unit.AB.missing]),
    (`VeryFaulty.Unit.Switch.test1902, #[
      `VeryFaulty.Unit.Switch.packing,`VeryFaulty.Unit.Switch.exceptional,
      `VeryFaulty.Unit.Switch.switch,`VeryFaulty.Unit.Switch.levels])]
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
      if n == `VeryFaulty.Unit.AB.premise || n == `VeryFaulty.Unit.Density.sequenceLoss ||
          (`VeryFaulty.Diagnostics).isPrefixOf n || (`VeryFaulty.Unit.Subdivision).isPrefixOf n ||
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
