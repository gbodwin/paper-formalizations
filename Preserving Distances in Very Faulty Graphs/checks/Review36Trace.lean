import Review36
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`Review36] do
    let mut count : Nat := 0
    for (name, _) in env.constants.toList do
      let fromProject := match env.getModuleIdxFor? name with
        | some idx => match moduleNames[idx.toNat]? with
          | some moduleName => root.isPrefixOf moduleName
          | none => false
        | none => false
      if fromProject then
        count := count + 1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Disallowed axiom {ax} in {name}"
    if count == 0 then
      throwError "No declarations found for {root}; the audit did not run"
    logInfo m!"Axiom audit passed: {count} declarations defined in {root} modules; allowed axioms: {allowed}"

open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let internal := fun n => match env.getModuleIdxFor? n with
    | some i => let m := mods[i.toNat]!
                #[`VeryFaulty,`Auxiliary,`Ledger,`Detour,`Conclusions,`Ties,`Obstacle,`Density,`Switch,`Review36].any (·.isPrefixOf m)
    | none => (`Review).isPrefixOf n
  let probes : Array (Name × Array Name) := #[
    (`VeryFaulty.Unit.Review36.audited, #[
      `VeryFaulty.Unit.Review36.adjacent,`VeryFaulty.Unit.Review36.bracket,
      `VeryFaulty.Unit.Review36.attach,`VeryFaulty.Unit.Switch.realizeLarge,
      `VeryFaulty.Unit.Switch.near,`VeryFaulty.Unit.Switch.force,`VeryFaulty.Unit.Matching.build,
      `VeryFaulty.Unit.Switch.splitBox,`VeryFaulty.Unit.Switch.Shell.bound,
      `VeryFaulty.Unit.AB.repaired,`VeryFaulty.Unit.AB.exact_pruning,
      `VeryFaulty.Unit.AB.layered,`VeryFaulty.Unit.AB.unique,`VeryFaulty.Unit.AB.survives,
      `VeryFaulty.Unit.AB.missing,`VeryFaulty.Unit.AB.glue,`VeryFaulty.Unit.AB.grid,
      `VeryFaulty.Unit.AB.double,`VeryFaulty.Unit.AB.lower,`VeryFaulty.Unit.Identify.shield,
      `VeryFaulty.Unit.Identify.sites,`VeryFaulty.Unit.Identify.lemmaB7,
      `VeryFaulty.Unit.OracleFamily.resize])]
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

#check VeryFaulty.Unit.Review36.audited
#print VeryFaulty.Unit.Approx
#print VeryFaulty.Unit.OracleFamily.Requires
