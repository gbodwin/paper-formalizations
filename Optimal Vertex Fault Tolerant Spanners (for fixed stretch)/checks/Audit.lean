import FixedStretch
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`VFTSpanners, `FixedStretch] do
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

#print axioms FixedStretch.theorem1_closed
#print axioms FixedStretch.theorem6
#print axioms FixedStretch.theorems2_4
#print axioms FixedStretch.theorems3_5
#print axioms FixedStretch.theorem5_fixed
#print axioms FixedStretch.lemma2
#print axioms FixedStretch.lemma3
#print axioms FixedStretch.lemma6
#print axioms FixedStretch.lemma7
#print axioms FixedStretch.lemma8
#print axioms FixedStretch.lemma9
#print axioms FixedStretch.lemma10
#print axioms FixedStretch.regular_bound
#print axioms FixedStretch.actual_four_walks
#print axioms FixedStretch.lemma4
#print axioms FixedStretch.girth_one
#print axioms FixedStretch.girth_two
#print axioms FixedStretch.girth_three
#print axioms FixedStretch.Reg.lemma5
#print axioms FixedStretch.induced_blocking
#print axioms FixedStretch.walk_upper
#print axioms FixedStretch.confirmed
#print axioms FixedStretch.Examples.bad_pair
#print axioms FixedStretch.Examples.shared_decoder
#print axioms FixedStretch.theorem4
#print axioms FixedStretch.theorem5
#print axioms Consumer.four_count
#print axioms Consumer.failed
#print axioms Consumer.query_check
#print axioms FixedStretch.power_iff
#print axioms FixedStretch.theorem4_real
#print axioms FixedStretch.theorem5_real
#print axioms FixedStretch.Grouping.near_walk
#print axioms FixedStretch.Grouping.replace_edge
#print axioms FixedStretch.Grouping.decoder_iff
#print axioms FixedStretch.Grouping.compress
#print axioms FixedStretch.Grouping.host_rate
#print axioms FixedStretch.Grouping.host_uniform_fails
#print axioms FixedStretch.Grouping.separation
#print axioms FixedStretch.Grouping.stretch_three
#print axioms FixedStretch.Rectangle.palette
#print axioms FixedStretch.Rectangle.dense
#print axioms FixedStretch.Rectangle.rectangles
#print axioms FixedStretch.Rectangle.global
#print axioms FixedStretch.Rectangle.fits
#print axioms FixedStretch.Rectangle.subquadratic
#print axioms FixedStretch.Rectangle.diagonal
#print axioms FixedStretch.Rectangle.separated
#print axioms FixedStretch.Transfer.scan
#print axioms FixedStretch.Transfer.transfer
#print axioms FixedStretch.Transfer.terminal
#print axioms FixedStretch.Transfer.compose
#print axioms FixedStretch.Transfer.all_graphs
#print axioms FixedStretch.Transfer.reduction
#print axioms FixedStretch.Transfer.supersaturation
#print axioms FixedStretch.Transfer.few_saturated
#print axioms FixedStretch.Transfer.round
#print axioms FixedStretch.Transfer.entropy
#print axioms FixedStretch.Transfer.threeRounds
#print axioms FixedStretch.Transfer.patch
#print axioms FixedStretch.Transfer.initial
#print axioms FixedStretch.Transfer.maximal
#print axioms FixedStretch.Transfer.shared
#print axioms FixedStretch.Transfer.density
#print axioms FixedStretch.Transfer.packed
#print axioms FixedStretch.Transfer.bill_bound
#print axioms FixedStretch.Transfer.eventually_size
#print axioms FixedStretch.Transfer.eventually_band
#print axioms FixedStretch.Transfer.tariff
#print axioms FixedStretch.Transfer.total_rate
#print axioms FixedStretch.Transfer.unweighted_oracle
#print axioms FixedStretch.Transfer.localBounds
#print axioms FixedStretch.Transfer.not_uniform
