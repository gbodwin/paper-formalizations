import VFTEmulators.Paper
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`VFTEmulators] do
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

#check VFTEmulators.theorem_1_1_online
#print axioms VFTEmulators.theorem_1_1_online
#check VFTEmulators.theorem_1_1_efficient
#print axioms VFTEmulators.theorem_1_1_efficient
#check VFTEmulators.algorithm_two_exact
#print axioms VFTEmulators.algorithm_two_exact
#check VFTEmulators.Inter.absorb_factor
#print axioms VFTEmulators.Inter.absorb_factor
#check VFTEmulators.Inter.to_headline
#print axioms VFTEmulators.Inter.to_headline
#check VFTEmulators.theorem_1_2
#print axioms VFTEmulators.theorem_1_2
#check VFTEmulators.theorem_1_3
#print axioms VFTEmulators.theorem_1_3
#print VFTEmulators.AllOrdersGirth
#check VFTEmulators.theorem_1_3_family
#print axioms VFTEmulators.theorem_1_3_family
#check VFTEmulators.theorem_1_3_of_supply
#print axioms VFTEmulators.theorem_1_3_of_supply
#check VFTEmulators.theorem_1_3_eventual
#print axioms VFTEmulators.theorem_1_3_eventual
#check VFTEmulators.theorem_1_3_all_orders
#print axioms VFTEmulators.theorem_1_3_all_orders
#check VFTEmulators.theorem_1_4
#print axioms VFTEmulators.theorem_1_4
#check VFTEmulators.theorem_1_5
#print axioms VFTEmulators.theorem_1_5
#check VFTEmulators.Fast.theorem_1_4_time
#print axioms VFTEmulators.Fast.theorem_1_4_time
#check VFTEmulators.Fast.theorem_1_5_time
#print axioms VFTEmulators.Fast.theorem_1_5_time
#check VFTEmulators.lemma_2_2
#print axioms VFTEmulators.lemma_2_2
#check VFTEmulators.Online.lemma_2_3_failure
#print axioms VFTEmulators.Online.lemma_2_3_failure
#check VFTEmulators.Online.Priority.global_failure
#print axioms VFTEmulators.Online.Priority.global_failure
#check VFTEmulators.Online.Union.concatenated_failure
#print axioms VFTEmulators.Online.Union.concatenated_failure
#check VFTEmulators.selector_counts
#print axioms VFTEmulators.selector_counts
#check VFTEmulators.Policy.Input.lemmas_2_4_2_5
#print axioms VFTEmulators.Policy.Input.lemmas_2_4_2_5
#check VFTEmulators.Policy.Input.sharp
#print axioms VFTEmulators.Policy.Input.sharp
#check VFTEmulators.lemma_2_6
#print axioms VFTEmulators.lemma_2_6
#check VFTEmulators.Policy.Input.lemma_2_7
#print axioms VFTEmulators.Policy.Input.lemma_2_7
#check VFTEmulators.Policy.any_selector
#print axioms VFTEmulators.Policy.any_selector
#check VFTEmulators.Policy.online_five
#print axioms VFTEmulators.Policy.online_five
#check VFTEmulators.lemma_3_1
#print axioms VFTEmulators.lemma_3_1
#check VFTEmulators.Length.var_lemma_3_2
#print axioms VFTEmulators.Length.var_lemma_3_2
#check VFTEmulators.Aggregate.originalLists
#print axioms VFTEmulators.Aggregate.originalLists
#check VFTEmulators.Aggregate.ruleLists
#print axioms VFTEmulators.Aggregate.ruleLists
#check VFTEmulators.Inter.var_spanner
#print axioms VFTEmulators.Inter.var_spanner
#check VFTEmulators.Inter.var_onlineSize
#print axioms VFTEmulators.Inter.var_onlineSize
#check VFTEmulators.Inter.one_representative
#print axioms VFTEmulators.Inter.one_representative
#check VFTEmulators.Inter.offered_uniform
#print axioms VFTEmulators.Inter.offered_uniform
#check VFTEmulators.Inter.path_conventions
#print axioms VFTEmulators.Inter.path_conventions
#check VFTEmulators.Inter.var_charged
#print axioms VFTEmulators.Inter.var_charged
#check VFTEmulators.Chrono.mass_one
#print axioms VFTEmulators.Chrono.mass_one
#check VFTEmulators.Chrono.mass_two
#print axioms VFTEmulators.Chrono.mass_two
#check VFTEmulators.Chrono.online
#print axioms VFTEmulators.Chrono.online
#check VFTEmulators.Gadget.lengthThree
#print axioms VFTEmulators.Gadget.lengthThree
#check VFTEmulators.Gadget.algorithm2_exact
#print axioms VFTEmulators.Gadget.algorithm2_exact
#check VFTEmulators.Overflow.growing
#print axioms VFTEmulators.Overflow.growing
#check VFTEmulators.lemma_3_7
#print axioms VFTEmulators.lemma_3_7
#check VFTEmulators.lemma_3_8
#print axioms VFTEmulators.lemma_3_8
#check VFTEmulators.lemma_3_9
#print axioms VFTEmulators.lemma_3_9
#check VFTEmulators.lemma_3_10
#print axioms VFTEmulators.lemma_3_10
#check VFTEmulators.Finder.lemma_4_1
#print axioms VFTEmulators.Finder.lemma_4_1
#check VFTEmulators.Finder.lemma_4_2
#print axioms VFTEmulators.Finder.lemma_4_2
#check VFTEmulators.Finder.lemma_4_3
#print axioms VFTEmulators.Finder.lemma_4_3
#check VFTEmulators.FullHop.counterexample
#print axioms VFTEmulators.FullHop.counterexample
#check VFTEmulators.weighted_skip
#print axioms VFTEmulators.weighted_skip
#check VFTEmulators.Stream.bounded_time
#print axioms VFTEmulators.Stream.bounded_time
#check VFTEmulators.Stream.exact_time
#print axioms VFTEmulators.Stream.exact_time
#check VFTEmulators.Policy.all_k
#print axioms VFTEmulators.Policy.all_k
#check VFTEmulators.Bern.counterexample
#print axioms VFTEmulators.Bern.counterexample
#check VFTEmulators.Bern.repaired
#print axioms VFTEmulators.Bern.repaired
#check VFTEmulators.Bern.sectionSix
#print axioms VFTEmulators.Bern.sectionSix
#check VFTEmulators.Bern.instantiate
#print axioms VFTEmulators.Bern.instantiate
#check VFTEmulators.Bern.zeroStretch
#print axioms VFTEmulators.Bern.zeroStretch
#print VFTEmulators.Emulator
#print VFTEmulators.Inter.growth
#print VFTEmulators.Inter.headline
#print VFTEmulators.Inter.Rate
#print VFTEmulators.EventualGirth
#print VFTEmulators.GirthFamily
#print VFTEmulators.Policy.Selector
#print VFTEmulators.selectedScan
#print VFTEmulators.selectedPaths
#print VFTEmulators.convention
#print VFTEmulators.completed
#print VFTEmulators.Policy.adapt
#print VFTEmulators.Stream.worst
#check VFTEmulators.fixed_price_lower
#print axioms VFTEmulators.fixed_price_lower
#check VFTEmulators.canonical_prices
#print axioms VFTEmulators.canonical_prices
#check VFTEmulators.fixed_price_cut
#print axioms VFTEmulators.fixed_price_cut
#check VFTEmulators.three_node_price
#print axioms VFTEmulators.three_node_price
#check VFTEmulators.regular_lower
#print axioms VFTEmulators.regular_lower
#check VFTEmulators.additive_two_lower
#print axioms VFTEmulators.additive_two_lower
#check VFTEmulators.additive_four_lower
#print axioms VFTEmulators.additive_four_lower
#check VFTEmulators.Stream.binary_close
#print axioms VFTEmulators.Stream.binary_close
#check VFTEmulators.Gadget.genericLengthThree
#print axioms VFTEmulators.Gadget.genericLengthThree
#check VFTEmulators.Gadget.exactFinal
#print axioms VFTEmulators.Gadget.exactFinal
