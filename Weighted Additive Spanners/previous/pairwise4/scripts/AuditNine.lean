import PairEight
import WeightedAdditive
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`PairEight] do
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

#print axioms WA.Exec.Nine.next_spec
#print axioms WA.Exec.Nine.batch_spec
#print axioms WA.Exec.Nine.fail_large
#print axioms WA.Exec.Nine.pool_eq
#print axioms WA.Exec.Nine.benefit_ends
#print axioms WA.Exec.Nine.prepare_spec
#print axioms WA.Exec.Nine.batch_receipt
#print axioms WA.Exec.Nine.phase_receipt
#print axioms WA.Exec.Nine.Legal.cores
#print axioms WA.Exec.Nine.near_iff
#print axioms WA.Exec.Nine.side_spec
#print axioms WA.Exec.Nine.two_cuts
#print axioms WA.Exec.Nine.shrink
#print axioms WA.Exec.Nine.coeff_tail
#print axioms WA.Exec.Nine.stages_spec
#print axioms WA.Exec.Nine.solve_spec
#print axioms WA.Exec.Nine.uniqueStep
#print axioms WA.Exec.Nine.front_spec
#print axioms WA.Exec.Nine.choose_spec
#print axioms WA.Exec.Nine.fallback_spec
#print axioms WA.Exec.Nine.reject_iff
#print axioms WA.Exec.Nine.run_spec
#print axioms WA.Exec.Nine.deterministic
#print axioms WA.Exec.Nine.any_tape
#print axioms WA.Exec.Nine.readback
#print axioms WA.Exec.Nine.readback_computed
#print axioms WA.Exec.Nine.batch_failure
#print axioms WA.Exec.Nine.batch686
#print axioms WA.Exec.Nine.batch_base
#print axioms WA.Exec.Nine.phase_base
#print axioms WA.Exec.Nine.receipt_iff
#print axioms WA.Exec.Nine.Legal.retained
#print axioms WA.Exec.Nine.Legal.paid
#print axioms WA.Exec.Nine.decision
#print axioms WA.Exec.Nine.Justified.forces
#print axioms WA.Exec.Nine.skip_iff
#print axioms WA.Exec.Nine.remain_iff
#print axioms WA.Exec.Nine.remain_eq
#print axioms WA.Exec.Nine.remain_mono
#print axioms WA.Exec.Nine.fourth_min
#print axioms WA.Exec.Nine.fourth_bounds
#print axioms WA.Exec.Nine.fourth_pos
#print axioms WA.Exec.Nine.exhausted
#print axioms WA.Exec.Nine.first
#print axioms WA.Exec.Nine.exhaustion_bound
#print axioms WA.Exec.Nine.phase_spec
#print axioms WA.Exec.Nine.base_spec
#print axioms WA.Exec.Nine.trial_sub
#print axioms WA.Exec.Nine.benefits
#print axioms WA.Exec.Nine.trial_spec
#print axioms main
