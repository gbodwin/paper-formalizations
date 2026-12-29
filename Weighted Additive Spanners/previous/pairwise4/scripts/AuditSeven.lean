import PairTwo
import WeightedAdditive
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`PairTwo] do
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

#print axioms WA.Exec.Pair.next_spec
#print axioms WA.Exec.Pair.batch_spec
#print axioms WA.Exec.Pair.fail_large
#print axioms WA.Exec.Pair.pool_eq
#print axioms WA.Exec.Pair.shrink
#print axioms WA.Exec.Pair.coeff_tail
#print axioms WA.Exec.Pair.stages_spec
#print axioms WA.Exec.Pair.solve_spec
#print axioms WA.Exec.Pair.cover_spec
#print axioms WA.Exec.Pair.fallback_spec
#print axioms WA.Exec.Pair.choose_tight
#print axioms WA.Exec.Pair.dynamic
#print axioms WA.Exec.Pair.optimal
#print axioms WA.Exec.Pair.route_spec
#print axioms WA.Exec.Pair.absent
#print axioms WA.Exec.Pair.reject_iff
#print axioms WA.Exec.Pair.run_spec
#print axioms WA.Exec.Pair.deterministic
#print axioms WA.Exec.Pair.any_tape
#print axioms WA.Exec.Pair.readback
#print axioms WA.Exec.Pair.readback_computed
#print axioms WA.Exec.Pair.buy_iff
#print axioms WA.Exec.Pair.patch_spec
#print axioms WA.Exec.Pair.base_spec
#print axioms WA.Exec.Pair.long_spec
#print axioms WA.Exec.Pair.batch_failure
#print axioms WA.Exec.Pair.batch686
#print axioms WA.Exec.Pair.batch_base
#print axioms WA.Exec.Pair.phase_base
#print axioms WA.Exec.Pair.receipt_iff
#print axioms WA.Exec.Pair.Legal.retained
#print axioms WA.Exec.Pair.Legal.paid
#print axioms WA.Exec.Pair.decision
#print axioms WA.Exec.Pair.Justified.forces
#print axioms WA.Exec.Pair.skip_iff
#print axioms WA.Exec.Pair.remain_iff
#print axioms WA.Exec.Pair.remain_eq
#print axioms WA.Exec.Pair.remain_mono
#print axioms WA.Exec.Pair.missed
#print axioms WA.Exec.Pair.best_mem
#print axioms WA.Exec.Pair.best_le
#print axioms WA.Exec.Pair.options_iff
#print axioms WA.Exec.Pair.book_iff
#print axioms WA.Exec.Pair.book_sound
#print axioms WA.Exec.Pair.route_sound
#print axioms WA.Exec.Pair.exhausted
#print axioms WA.Exec.Pair.first
#print axioms WA.Exec.Pair.exhaustion_bound
#print axioms WA.Exec.Pair.phase_spec
#print axioms WA.Exec.Pair.trial_sub
#print axioms WA.Exec.Pair.trial_spec
#print axioms main
