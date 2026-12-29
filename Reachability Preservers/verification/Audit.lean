import ReachabilityPreservers
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut n : Nat := 0
  let mut counts : NameMap Nat := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := modules[idx.toNat]!
      if (`ReachabilityPreservers).isPrefixOf m then
        n := n + 1
        counts := counts.insert m ((counts.find? m).getD 0 + 1)
        for a in ← Lean.collectAxioms name do
          unless allowed.contains a do throwError "Unexpected dependency {a} in {name}"
  if n == 0 then throwError "No declarations found"
  for (m,k) in counts do logInfo m!"{m} checked {k}"
  logInfo m!"Checked {n} declarations recursively against {allowed}"

open ReachabilityPreservers
#print axioms theorem_one
#print axioms theorem_two
#print axioms theorem_nine_model
#print axioms theorem_eleven_finite
#print axioms Directions.theorem_five
#print axioms Parabola.theorem_six
#print axioms theorem_thirteen
#print axioms theorem_fifteen
#print axioms theorem_three_scans
#print axioms theorem_nine_scans
#print axioms theorem_four_finite
#print axioms cascade_exact
#print axioms theorem_four_ratio
#print axioms Uniform.theorem_nine
#print axioms Uniform.rank_exists
#print axioms Counters.trial
#print axioms Counters.update
#print axioms Jump.combine_spec
#print axioms Jump.detect_spec
#print axioms length_incompatible
#print axioms zero_length
#print axioms Search.solve_spec
#print axioms Search.executable_ratio
#print axioms Schedule.sweep_first
#print axioms Journal.notify
#print axioms Service.sync
#print axioms Service.exact_row
#print axioms Service.same_law
#print axioms Service.clock_bound
#print axioms Thin.lemma_two
#print axioms Thin.play_iff
#print axioms Thin.sample_cost
#print axioms Joint.ratio
#print axioms Bounded.candidate_bound
#print axioms Bounded.unconditional
#print axioms Density.solve_spec
#print axioms Density.popular
#print axioms Density.fourth
#print axioms Density.integral
#print axioms Density.quarter
#print axioms Density.tradeoff
#print axioms Density.Policy.reduce
#print axioms Density.Policy.total
#print axioms Density.bridge
#print axioms Density.ratio
#print axioms Density.long_only
#print axioms Rounding.cut_bound
#print axioms Rounding.integral
#print axioms Rounding.peak
#print axioms Rounding.miss
#print axioms Rounding.chance
#print axioms Rounding.backbone_spec
#print axioms Rounding.resources
#print axioms Rounding.guarantee
#print axioms Rounding.adaptive
#print axioms Rounding.small_bound
#print axioms Rounding.ratio
#print axioms Rounding.realized
#print axioms Rounding.costs
#print axioms MDGC.odds
#print axioms MDGC.earned
#print axioms MDGC.amplified
#print axioms MDGC.concentration
#print axioms MDGC.relative
#print axioms MDGC.compare
#print axioms MDGC.pattern_spec
#print axioms MDGC.embed
#print axioms MDGC.nodes
#print axioms MDGC.fixed_root
#print axioms MDGC.junctions
#print axioms MDGC.growth
#print axioms MDGC.ratio
#print axioms MDGC.graft
#print axioms MDGC.ancestor
#print axioms MDGC.sparse
#print axioms MDGC.tower
#print axioms MDGC.height_bound
#print axioms MDGC.unrestricted
#print axioms MDGC.approximation
#print axioms Cert.primal_iff
#print axioms Cert.can_flow
#print axioms Cert.route
#print axioms Cert.lower
#print axioms Cert.flow_optimal
#print axioms Cert.flow_sound
#print axioms MDGC.treePrimal_iff
#print axioms MDGC.can_tree
#print axioms MDGC.fee_bound
#print axioms MDGC.dual_bound
#print axioms MDGC.tree_optimal
#print axioms MDGC.tree_sound
#print axioms Cert.services
#print axioms Cert.certified
#print axioms Cert.audit_iff
#print axioms Cert.residual_count
#print axioms Cert.Example.passes
#print axioms Cert.Example.both
#print axioms FM.strong
#print axioms FM.minimize
#print axioms FM.project_size
#print axioms Network.lift
#print axioms Network.lower
#print axioms Network.optimal_price
#print axioms Network.separate
#print axioms Network.flow_complete
#print axioms Network.flow_exists
#print axioms MDGC.attain
#print axioms MDGC.tree_complete
#print axioms MDGC.tree_exists
#print axioms Cert.tree_iff
#print axioms Cert.flow_iff
#print axioms Cert.every
#print axioms Cert.existence
#print axioms Run.lift
#print axioms Run.Problem.reduce
#print axioms Run.Problem.solved
#print axioms Network.ready
#print axioms Network.charges
#print axioms Network.converted
#print axioms Network.passes
#print axioms MDGC.tree_ready
#print axioms MDGC.blended
#print axioms MDGC.collected
#print axioms MDGC.passes
#print axioms Cert.build
#print axioms Cert.all_inputs
#print axioms Cert.built
#print axioms Cert.produced
#print axioms Run.row_count
#print axioms Run.next_fit
#print axioms Run.space_eq
#print axioms Run.sizes
#print axioms MDGC.expansions
#print axioms MDGC.Sep.scanned
#print axioms MDGC.Sep.spec
#print axioms MDGC.Sep.separates
#print axioms MDGC.Sep.limit_bound
#print axioms MDGC.Sep.cut_check
#print axioms MDGC.Sep.loop_ok
#print axioms MDGC.Sep.run_ok
#print axioms MDGC.Sep.unique_rows
#print axioms MDGC.Sep.passes
#print axioms MDGC.Sparse.upper
#print axioms MDGC.Sparse.tight
#print axioms MDGC.Sparse.counts
#print axioms MDGC.Sparse.lift_iff
#print axioms MDGC.Sparse.projection
#print axioms MDGC.Sparse.optimal_iff
#print axioms MDGC.Sparse.issued
#print axioms MDGC.Sparse.universal
#print axioms Cert.each
#print axioms Cert.verified
#print axioms Cert.separated_ratio
#print axioms ReachabilityPreservers.Short.small
#print axioms ReachabilityPreservers.Short.normalized
#print axioms ReachabilityPreservers.Short.LP.complete
#print axioms ReachabilityPreservers.Short.LP.sound
#print axioms ReachabilityPreservers.Short.LP.short
#print axioms ReachabilityPreservers.Short.LP.checked
#print axioms ReachabilityPreservers.Short.LP.widths
#print axioms ReachabilityPreservers.Short.LP.encoding
#print axioms ReachabilityPreservers.Short.LP.partial_sums
#print axioms ReachabilityPreservers.Short.LP.valid
#print axioms ReachabilityPreservers.Short.LP.good
#print axioms MDGC.Sparse.graph_size
#print axioms MDGC.Sparse.dimensions
#print axioms MDGC.Sparse.amount_eq
#print axioms MDGC.Sparse.equivalence
#print axioms MDGC.Sparse.feasible_iff
#print axioms MDGC.Sparse.minimum
#print axioms MDGC.Sparse.exact_iff
#print axioms MDGC.Sparse.certificate
#print axioms MDGC.Sparse.direct
#print axioms MDGC.Sparse.solves
#print axioms MDGC.Sparse.ratio
#print axioms Network.Layer.equivalence
#print axioms Network.Layer.price_eq
#print axioms Network.Layer.possible
#print axioms Network.Layer.dimensions
#print axioms Network.Layer.depth_bound
#print axioms Network.Layer.normalized
#print axioms Network.Layer.from_scale
#print axioms Network.Layer.optimum
#print axioms Network.Layer.exact_iff
#print axioms Network.Layer.certificate
#print axioms Network.Layer.arithmetic
#print axioms Network.Layer.sizes_checked
#print axioms ReachabilityPreservers.Short.clear_bound
#print axioms ReachabilityPreservers.Short.LP.accepted
#print axioms Network.Direct.checked
#print axioms Network.Direct.exact_cost
#print axioms Network.Layer.infeasible
#print axioms Network.Layer.native_optimal
#print axioms Network.Layer.solved
#print axioms Network.Layer.oracle_size
#print axioms Network.Layer.refines
#print axioms Network.Layer.no_fallback
#print axioms Network.Layer.same
#print axioms Network.Layer.requests
#print axioms Network.Layer.supported
#print axioms Network.Layer.combined
