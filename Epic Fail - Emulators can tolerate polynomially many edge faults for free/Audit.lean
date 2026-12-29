import EpicFail
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`EpicFail] do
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

#print axioms EpicFail.algorithm_one_correct
#print axioms EpicFail.greedy_certificate
#print axioms EpicFail.lower_all
#print axioms EpicFail.algorithm_two_correct
#print axioms EpicFail.algorithm_two_blocks
#print axioms EpicFail.Fan.literal_counterexample
#print axioms EpicFail.Three.theorem_four_one
#print axioms EpicFail.Three.theorem_one_two
#print axioms EpicFail.Three.corollary_one_three
#print axioms EpicFail.Three.five_emulator
#print axioms EpicFail.Two.theorem_one_six_upper
#print axioms EpicFail.Cloud.obstruction
#print axioms EpicFail.Cloud.dichotomy
#print axioms EpicFail.Cloud.lower
#print axioms EpicFail.Incidence.theorem_eight_two
#print axioms EpicFail.Review.statement_check
#print axioms EpicFail.Appendix.sparse_counterexample
#print axioms EpicFail.Odd.core_half
#print axioms EpicFail.Odd.counting
#print axioms EpicFail.Odd.free
#print axioms EpicFail.Odd.lift_double
#print axioms EpicFail.Odd.split_graph
#print axioms EpicFail.Odd.conditional_four_two
#print axioms EpicFail.Odd.conditional_one_four
#print axioms EpicFail.Odd.conditional_one_five
#print axioms EpicFail.Odd.exchange
#print axioms EpicFail.Odd.short_count
#print axioms EpicFail.Odd.leg_count
#print axioms EpicFail.Odd.general_dispersion
#print axioms EpicFail.Odd.theorem_four_two
#print axioms EpicFail.Odd.theorem_one_four
#print axioms EpicFail.Odd.corollary_one_five
#print axioms EpicFail.Odd.odd_emulator
#print axioms EpicFail.Search.witness
#print axioms EpicFail.Search.yes
#print axioms EpicFail.Search.theorem_seven_two
#print axioms EpicFail.Search.feasible_iff
#print axioms EpicFail.Search.algorithm_two_odd
#print axioms EpicFail.Search.algorithm_two_five
#print axioms EpicFail.Search.build_spec
#print axioms EpicFail.Odd.three_meet
#print axioms EpicFail.Odd.all_three
#print axioms EpicFail.Odd.all_odd
#print axioms EpicFail.Odd.lemma_four_seven
#print axioms EpicFail.Odd.normalization
#print axioms EpicFail.Baseline.lower
#print axioms EpicFail.Baseline.upper
#print axioms EpicFail.Review.walk_iff
#print axioms EpicFail.Review.one_one_upper
#print axioms EpicFail.Review.one_one_lower
#print axioms EpicFail.Review.one_two
#print axioms EpicFail.Review.one_three
#print axioms EpicFail.Review.one_four
#print axioms EpicFail.Review.one_five
#print axioms EpicFail.Review.one_six_upper
#print axioms EpicFail.Review.one_six_lower
#print axioms EpicFail.Review.one_seven
#print axioms EpicFail.Review.one_four_poly
#print axioms EpicFail.Pairs.equivalence
#print axioms EpicFail.Pairs.failure
#print axioms EpicFail.Wenger.witness
#print axioms EpicFail.Wenger.baseline
#print axioms EpicFail.Search.adjacent
#print axioms EpicFail.Search.build_with_cost
#print axioms EpicFail.Review.oversized
#print axioms EpicFail.Rates.Fits
#print axioms EpicFail.Rates.FreeAt
#print axioms EpicFail.Rates.necessary
#print axioms EpicFail.Rates.bounded_three
#print axioms EpicFail.Rates.odd_free
#print axioms EpicFail.Rates.five_free
#print axioms EpicFail.Rates.one_free
#print axioms EpicFail.Rates.ceiling
#print axioms EpicFail.Rates.three_ceiling
#print axioms EpicFail.Rates.odd_range
#print axioms EpicFail.Rates.five_range
#print axioms EpicFail.Work.bfs_spec
#print axioms EpicFail.Work.check_spec
#print axioms EpicFail.Work.approximation
#print axioms EpicFail.Work.sorted
#print axioms EpicFail.Work.construct
#print axioms EpicFail.Work.polynomial
#print axioms EpicFail.Work.end_to_end
#print axioms EpicFail.Work.odd
#print axioms EpicFail.Work.five
#print axioms EpicFail.Work.three
#print axioms EpicFail.Odd.Peel
#print axioms EpicFail.Odd.peel_exists
#print axioms EpicFail.Odd.Peel.greatest
#print axioms EpicFail.Odd.Peel.unique
#print axioms EpicFail.Odd.survives
#print axioms EpicFail.Odd.iterative_half
#print axioms EpicFail.ChainReading.oriented
#print axioms EpicFail.ChainReading.valid
#print axioms EpicFail.ChainReading.ordered
#print axioms EpicFail.ChainReading.outward_blocked
#print axioms EpicFail.ChainReading.unblocked_not_chain
#print axioms EpicFail.WeightChoice.optimal
#print axioms EpicFail.WeightChoice.arbitrary
#print axioms EpicFail.WeightChoice.unchanged
#print axioms EpicFail.WeightChoice.separation
#print axioms EpicFail.Odd.mean_branch
#print axioms EpicFail.Odd.mean_legs
#print axioms EpicFail.Odd.zero_count
#print axioms EpicFail.Rounded.SCUM
#print axioms EpicFail.Rounded.line_inj
#print axioms EpicFail.Rounded.counting
#print axioms EpicFail.Rounded.lemma_four_seven
#print axioms EpicFail.Rounded.mean_branch
#print axioms EpicFail.Rounded.average_comparison
#print axioms EpicFail.Pack.allowed
#print axioms EpicFail.Pack.proj
#print axioms EpicFail.Pack.graph
#print axioms EpicFail.Pack.induced
#print axioms EpicFail.Pack.faithful
#print axioms EpicFail.Pack.order
#print axioms EpicFail.Pack.degree
#print axioms EpicFail.Pack.incident_degree
#print axioms EpicFail.Pack.size
#print axioms EpicFail.Pack.project
#print axioms EpicFail.Pack.girth
#print axioms EpicFail.Pack.no_blocks
#print axioms EpicFail.LongLegs.grow
#print axioms EpicFail.LongLegs.valid
#print axioms EpicFail.LongLegs.many
#print axioms EpicFail.LongLegs.Pair
#print axioms EpicFail.LongLegs.pair
#print axioms EpicFail.LongLegs.packed
#print axioms EpicFail.LongLegs.mean
#print axioms EpicFail.LongLegs.mean_bounds
#print axioms EpicFail.LongLegs.ratio
#print axioms EpicFail.LongLegs.cubic
#print axioms EpicFail.LongLegs.escape
#print axioms EpicFail.Pack.exact_mean
#print axioms EpicFail.Pack.regular
#print axioms EpicFail.Pack.full_count
#print axioms EpicFail.Pack.Family
#print axioms EpicFail.Pack.family
#print axioms EpicFail.Pack.prime_family
#print axioms EpicFail.Pack.counterexample
#print axioms EpicFail.Pack.Uniform
#print axioms EpicFail.Pack.no_uniform
#print axioms EpicFail.Search.Segments.least
#print axioms EpicFail.Search.Segments.shortest
#print axioms EpicFail.Search.Segments.via
#print axioms EpicFail.Search.Segments.disjoint
#print axioms EpicFail.Search.Segments.splice
#print axioms EpicFail.Search.Segments.split
#print axioms EpicFail.Search.Segments.stitch
#print axioms EpicFail.Search.Segments.orient
#print axioms EpicFail.Search.Segments.take_segments
#print axioms EpicFail.Search.Segments.oriented_hit
#print axioms EpicFail.Search.Segments.raw
#print axioms EpicFail.Search.Segments.candidate
#print axioms EpicFail.Search.Segments.raw_hit
#print axioms EpicFail.Search.Segments.detects
#print axioms EpicFail.Search.Segments.four
#print axioms EpicFail.Search.Segments.witness
#print axioms EpicFail.Search.Segments.yes
#print axioms EpicFail.Search.Segments.correct
#print axioms EpicFail.Search.Segments.same_verdict
#print axioms EpicFail.Search.Segments.direct_example
#print axioms EpicFail.Search.Segments.missing
#print axioms EpicFail.Search.Segments.scans
#print axioms EpicFail.Search.Segments.scans_spec
#print axioms EpicFail.Search.Segments.measured
#print axioms EpicFail.Search.Segments.inspections
#print axioms EpicFail.FixedWeights.Static
#print axioms EpicFail.FixedWeights.forced
#print axioms EpicFail.FixedWeights.compare
#print axioms EpicFail.FixedWeights.incompatible
#print axioms EpicFail.FixedWeights.impossible
#print axioms EpicFail.FixedWeights.criterion
#print axioms EpicFail.FixedWeights.hybrid
#print axioms EpicFail.FixedWeights.hybrid_exact
#print axioms EpicFail.FixedWeights.separation
