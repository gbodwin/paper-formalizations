import SparseV1
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`SparseV1] do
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

#print axioms SparseV1.theorem_one
#print axioms SparseV1.first_tradeoff
#print axioms SparseV1.emulator_tradeoff
#print axioms SparseV1.second_tradeoff
#print axioms SparseV1.theorem_two
#print axioms SparseV1.theorem_three
#print axioms SparseV1.create
#print axioms SparseV1.sections
#print axioms SparseV1.Original.cluster
#print axioms SparseV1.Original.claim_one
#print axioms SparseV1.Original.finish
#print axioms SparseV1.Original.lemma_one
#print axioms SparseV1.Original.strip_union_bound
#print axioms SparseV1.Original.claim_two
#print axioms SparseV1.Original.blocks
#print axioms SparseV1.Original.lemma_three
#print axioms SparseV1.Original.short_remainder
#print axioms SparseV1.Rail.family
#print axioms SparseV1.Rail.parameters
#print axioms SparseV1.Rail.run
#print axioms SparseV1.Rail.continuations
#print axioms SparseV1.Rail.order
#print axioms SparseV1.Rail.coherent
#print axioms SparseV1.Rail.loss
#print axioms SparseV1.corrected
#print axioms SparseV1.Original.ranked_exists
#print axioms SparseV1.Original.best_exists
#print axioms SparseV1.Original.shared
#print axioms SparseV1.Original.catalogue
#print axioms SparseV1.Original.Best.available
#print axioms SparseV1.Original.before
#print axioms SparseV1.Original.exact_strip
#print axioms SparseV1.Original.claim_three
#print axioms SparseV1.Original.algorithm_three
#print axioms SparseV1.Original.demand_size
#print axioms SparseV1.Original.query_bounds
#print axioms SparseV1.Original.greedy_run
#print axioms SparseV1.Original.greedy_bound
#print axioms SparseV1.Original.lemma_four
#print axioms SparseV1.Original.sampling
#print axioms SparseV1.Original.claim_four_hits
#print axioms SparseV1.Original.algorithm_four
#print axioms SparseV1.Original.claim_four_emulator
#print axioms SparseV1.Original.claim_four_spanner
#print axioms SparseV1.Original.remainder_family
#print axioms SparseV1.Original.first_printed
#print axioms SparseV1.Original.emulator_size
#print axioms SparseV1.Original.spanner_size
#print axioms SparseV1.Original.flexible_error
