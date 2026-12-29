import PairFour
import WeightedAdditive
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`PairFour] do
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

#print axioms WA.Exec.Demand.next_spec
#print axioms WA.Exec.Demand.batch_spec
#print axioms WA.Exec.Demand.fail_large
#print axioms WA.Exec.Demand.pool_eq
#print axioms WA.Exec.Demand.alternatives
#print axioms WA.Exec.Demand.batch_receipt
#print axioms WA.Exec.Demand.phase_receipt
#print axioms WA.Exec.Demand.Legal.trials
#print axioms WA.Exec.Demand.Legal.purchases
#print axioms WA.Exec.Demand.scan_spec
#print axioms WA.Exec.Demand.shrink
#print axioms WA.Exec.Demand.coeff_tail
#print axioms WA.Exec.Demand.stages_spec
#print axioms WA.Exec.Demand.solve_spec
#print axioms WA.Exec.Demand.fallback_spec
#print axioms WA.Exec.Demand.trial_spec
#print axioms WA.Exec.Demand.middle
#print axioms WA.Exec.Demand.reject_iff
#print axioms WA.Exec.Demand.run_spec
#print axioms WA.Exec.Demand.deterministic
#print axioms WA.Exec.Demand.any_tape
#print axioms WA.Exec.Demand.theorem8
#print axioms WA.Exec.Demand.readback
#print axioms WA.Exec.Demand.readback_computed
#print axioms WA.Exec.Demand.batch_failure
#print axioms WA.Exec.Demand.batch686
#print axioms WA.Exec.Demand.batch_base
#print axioms WA.Exec.Demand.phase_base
#print axioms WA.Exec.Demand.receipt_iff
#print axioms WA.Exec.Demand.Legal.retained
#print axioms WA.Exec.Demand.Legal.paid
#print axioms WA.Exec.Demand.seventh_min
#print axioms WA.Exec.Demand.seventh_bounds
#print axioms WA.Exec.Demand.seventh_pos
#print axioms WA.Exec.Demand.exhausted
#print axioms WA.Exec.Demand.first
#print axioms WA.Exec.Demand.exhaustion_bound
#print axioms WA.Exec.Demand.phase_spec
#print axioms WA.Exec.Demand.order_spec
#print axioms WA.Exec.Demand.base_spec
#print axioms WA.Exec.Demand.trial_sub
#print axioms WA.Exec.Demand.trial_size
#print axioms main
