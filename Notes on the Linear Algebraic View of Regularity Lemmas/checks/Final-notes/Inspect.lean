import Endpoints
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`Notes.Core,`Notes.Matrix,`Notes.Partition,`Notes.Discrepancy,`Notes.Regularity,`Notes.Equal,`Directions,`Endpoints] do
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

#check @Endpoints.embed
#print axioms Endpoints.embed
#check @Endpoints.actual_length
#print axioms Endpoints.actual_length
#check @Endpoints.actual_stop
#print axioms Endpoints.actual_stop
#check @Endpoints.first_step
#print axioms Endpoints.first_step
#check @Endpoints.growth32
#print axioms Endpoints.growth32
#check @Endpoints.height
#print axioms Endpoints.height
#check @Endpoints.rounded
#print axioms Endpoints.rounded
#check @Endpoints.strict_mass
#print axioms Endpoints.strict_mass
#check @Endpoints.strict11
#print axioms Endpoints.strict11
