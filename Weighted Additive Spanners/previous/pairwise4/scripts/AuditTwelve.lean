import AllEight
import WeightedAdditive
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`AllEight] do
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

#print axioms WA.Exec.Eight.rounding
#print axioms WA.Exec.Eight.charge_size
#print axioms WA.Exec.Eight.roots_spec
#print axioms WA.Exec.Eight.greedy_size
#print axioms WA.Exec.Eight.near_spec
#print axioms WA.Exec.Eight.link_spec
#print axioms WA.Exec.Eight.trial_spec
#print axioms WA.Exec.Eight.split_size
#print axioms WA.Exec.Eight.core_mean
#print axioms WA.Exec.Eight.trial_mean
#print axioms WA.Exec.Eight.power_bound
#print axioms WA.Exec.Eight.rejection
#print axioms WA.Exec.Eight.reject_iff
#print axioms WA.Exec.Eight.run_spec
#print axioms WA.Exec.Eight.strict_size
#print axioms WA.Exec.Eight.reference_size
#print axioms WA.Exec.Eight.readback
#print axioms WA.Exec.Eight.readback_computed
#print axioms WA.Exec.Eight.cube_min
#print axioms WA.Exec.Eight.cube_bounds
#print axioms WA.Exec.Eight.cube_pos
#print axioms WA.Exec.Eight.degree_le
#print axioms WA.Exec.Eight.exhausted
#print axioms WA.Exec.Eight.attempt_spec
#print axioms WA.Exec.Eight.solve_spec
#print axioms WA.Exec.Eight.failure
#print axioms main
