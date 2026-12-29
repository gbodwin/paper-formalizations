import AllFour
import WeightedAdditive
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`AllFour] do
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

#print axioms WA.Exec.Four.next_spec
#print axioms WA.Exec.Four.batch_spec
#print axioms WA.Exec.Four.fail_large
#print axioms WA.Exec.Four.pool_eq
#print axioms WA.Exec.Four.layers_iff
#print axioms WA.Exec.Four.valid
#print axioms WA.Exec.Four.limited_sound
#print axioms WA.Exec.Four.improve
#print axioms WA.Exec.Four.batch_receipt
#print axioms WA.Exec.Four.phase_receipt
#print axioms WA.Exec.Four.Legal.trials
#print axioms WA.Exec.Four.Legal.purchases
#print axioms WA.Exec.Four.choose_spec
#print axioms WA.Exec.Four.stages_spec
#print axioms WA.Exec.Four.solve_spec
#print axioms WA.Exec.Four.fallback_spec
#print axioms WA.Exec.Four.trial_spec
#print axioms WA.Exec.Four.dynamic
#print axioms WA.Exec.Four.complete
#print axioms WA.Exec.Four.optimal
#print axioms WA.Exec.Four.reject_iff
#print axioms WA.Exec.Four.run_spec
#print axioms WA.Exec.Four.theorem11
#print axioms WA.Exec.Four.readback
#print axioms WA.Exec.Four.readback_computed
#print axioms WA.Exec.Four.batch_failure
#print axioms WA.Exec.Four.batch686
#print axioms WA.Exec.Four.links_spec
#print axioms WA.Exec.Four.keep
#print axioms WA.Exec.Four.bought
#print axioms WA.Exec.Four.receipt_iff
#print axioms WA.Exec.Four.paid_iff
#print axioms WA.Exec.Four.remain_iff
#print axioms WA.Exec.Four.remain_eq
#print axioms WA.Exec.Four.remain_mono
#print axioms WA.Exec.Four.fifth_min
#print axioms WA.Exec.Four.fifth_bounds
#print axioms WA.Exec.Four.fifth_pos
#print axioms WA.Exec.Four.degree
#print axioms WA.Exec.Four.short
#print axioms WA.Exec.Four.exhausted
#print axioms WA.Exec.Four.first
#print axioms WA.Exec.Four.exhaustion_bound
#print axioms WA.Exec.Four.phase_spec
#print axioms WA.Exec.Four.trial_sub
#print axioms WA.Exec.Four.trial_size
#print axioms WA.Exec.Four.alternatives
#print axioms main
