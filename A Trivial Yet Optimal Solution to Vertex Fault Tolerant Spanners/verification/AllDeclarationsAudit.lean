import VFTSpanners
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`VFTSpanners] do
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

#print axioms VFTSpanners.eft_greedy_theorem_one
#print axioms VFTSpanners.eft_corollary_two
#print axioms VFTSpanners.edgeCovered_iff_distance
#print axioms VFTSpanners.edgeCovered_iff_all_faults_of_absent
#print axioms VFTSpanners.vft_corollary_two_real
#print axioms VFTSpanners.eft_corollary_two_real
#print axioms VFTSpanners.edge_blocking_limitation_faults
#print axioms VFTSpanners.naiveQuerySchedule_exponential
#print axioms VFTSpanners.vft_greedy_theorem_one
#print axioms VFTSpanners.corollary_two
#print axioms VFTSpanners.edgeGreedyOutput_edgeBlocking
#print axioms VFTSpanners.all_orders
#print axioms VFTSpanners.all_orders_corollary
#print axioms VFTSpanners.lemma_four_ceiling
#print axioms VFTSpanners.edge_blocking_limitation_all_n
#print axioms VFTSpanners.limitation_rounded
#print axioms VFTSpanners.cartesian_obstruction
#print axioms VFTSpanners.blowup_pairs_exact
#print axioms VFTSpanners.literal_dense_obstruction
#print axioms VFTSpanners.eagerQueries_bounds
#print axioms VFTSpanners.faultList_nodup
#print axioms VFTSpanners.covered_faultList
#print axioms VFTSpanners.edgeCovered_faultList
