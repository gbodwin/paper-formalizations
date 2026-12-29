import AllTwo
import WeightedAdditive
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`AllTwo] do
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

#print axioms WA.Exec.Two.branch_spec
#print axioms WA.Exec.Two.tight_iff
#print axioms WA.Exec.Two.step_exists
#print axioms WA.Exec.Two.tree_spec
#print axioms WA.Exec.Two.forest_spec
#print axioms WA.Exec.Two.stars_eq
#print axioms WA.Exec.Two.trial_spec
#print axioms WA.Exec.Two.choose_spec
#print axioms WA.Exec.Two.roots_spec
#print axioms WA.Exec.Two.greedy_size
#print axioms WA.Exec.Two.miss_half
#print axioms WA.Exec.Two.star_mean
#print axioms WA.Exec.Two.trial_mean
#print axioms WA.Exec.Two.exhausted
#print axioms WA.Exec.Two.attempt_spec
#print axioms WA.Exec.Two.solve_spec
#print axioms WA.Exec.Two.tape_length
#print axioms WA.Exec.Two.rejection
#print axioms WA.Exec.Two.failure
#print axioms WA.Exec.Two.reject_iff
#print axioms WA.Exec.Two.run_spec
#print axioms WA.Exec.Two.readback
#print axioms WA.Exec.Two.readback_computed
#print axioms main
