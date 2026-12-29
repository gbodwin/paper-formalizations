import Amplification.AllSizes
import Amplification.Amplify
import Amplification.Arms
import Amplification.Canonical
import Amplification.Clique
import Amplification.Corollaries
import Amplification.Counting
import Amplification.Dense
import Amplification.Detour
import Amplification.Double
import Amplification.Edges
import Amplification.Leaves
import Amplification.Line
import Amplification.Main
import Amplification.Matching
import Amplification.Minimal
import Amplification.Pad
import Amplification.Params
import Amplification.Partition
import Amplification.Prepare
import Amplification.Product
import Amplification.Projection
import Amplification.RealRates
import Amplification.Routes
import Amplification.Size
import Amplification.Sparse
import Amplification.Statement
import Amplification.Threshold
import Amplification.Transfer
import Amplification.Upper
import Amplification
import AuthorReview.BCE
import AuthorReview.Bridge
import AuthorReview.Fold
import AuthorReview.Uniform
import Consequences.Band
import Consequences.Comparison
import Consequences.Girth
import Consequences.Limits
import Consequences.Long
import Consequences.Power
import Consequences.Tight
import Consequences.Tracks
import Detail.Double
import Detail.Example
import Detail.Incidence
import Detail.Layers
import Extension.Accounting
import Extension.Boundary
import Extension.Detour
import Extension.Exact
import Extension.Linear
import Extension.Missing
import Extension.Pad
import Extension.Plateau
import Extension.Scale
import Extension.Scope
import Extension.Segment
import Extension.Small
import Extension.Tables
import Extension.Tokens
import Final.Chain
import Final.Limits
import Final.Mark
import Final.Peel
import Final.Purchase
import Final.Saturation
import Final.Trigger
import Final.Window
import Geometry.Applications
import Geometry.Attach
import Geometry.Cert
import Geometry.Chart
import Geometry.Grid
import Geometry.Layouts
import Geometry.Line
import Geometry.Near
import Geometry.Pack
import Geometry.Round
import Geometry.Support
import Geometry.Trees
import History.Boundary
import History.Compare
import History.Floors
import History.Force
import History.Interpolate
import History.Orbit
import History.Pair
import History.Power
import History.Product
import History.Round
import History.Tokens
import History.Unchanged
import Precision.Compare
import Precision.Required
import TokenProof.Arrange
import TokenProof.Bounds
import TokenProof.Build
import TokenProof.Charge
import TokenProof.Clones
import TokenProof.Congestion
import TokenProof.Finish
import TokenProof.Flow
import TokenProof.FromInput
import TokenProof.Ports
import TokenProof.Run
import TokenProof.Spread
import TokenProof.Tuning
import TokenProof.Tuple
import verification.Contracts
import Lean.Util.CollectAxioms
import Gate.Counting
import Release.Fraction

/- Match by exact defining module, including generated and private declarations. -/
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let roots : Array Name := #[
    `Amplification.AllSizes,
    `Amplification.Amplify,
    `Amplification.Arms,
    `Amplification.Canonical,
    `Amplification.Clique,
    `Amplification.Corollaries,
    `Amplification.Counting,
    `Amplification.Dense,
    `Amplification.Detour,
    `Amplification.Double,
    `Amplification.Edges,
    `Amplification.Leaves,
    `Amplification.Line,
    `Amplification.Main,
    `Amplification.Matching,
    `Amplification.Minimal,
    `Amplification.Pad,
    `Amplification.Params,
    `Amplification.Partition,
    `Amplification.Prepare,
    `Amplification.Product,
    `Amplification.Projection,
    `Amplification.RealRates,
    `Amplification.Routes,
    `Amplification.Size,
    `Amplification.Sparse,
    `Amplification.Statement,
    `Amplification.Threshold,
    `Amplification.Transfer,
    `Amplification.Upper,
    `Amplification,
    `AuthorReview.BCE,
    `AuthorReview.Bridge,
    `AuthorReview.Fold,
    `AuthorReview.Uniform,
    `Consequences.Band,
    `Consequences.Comparison,
    `Consequences.Girth,
    `Consequences.Limits,
    `Consequences.Long,
    `Consequences.Power,
    `Consequences.Tight,
    `Consequences.Tracks,
    `Detail.Double,
    `Detail.Example,
    `Detail.Incidence,
    `Detail.Layers,
    `Extension.Accounting,
    `Extension.Boundary,
    `Extension.Detour,
    `Extension.Exact,
    `Extension.Linear,
    `Extension.Missing,
    `Extension.Pad,
    `Extension.Plateau,
    `Extension.Scale,
    `Extension.Scope,
    `Extension.Segment,
    `Extension.Small,
    `Extension.Tables,
    `Extension.Tokens,
    `Final.Chain,
    `Final.Limits,
    `Final.Mark,
    `Final.Peel,
    `Final.Purchase,
    `Final.Saturation,
    `Final.Trigger,
    `Final.Window,
    `Geometry.Applications,
    `Geometry.Attach,
    `Geometry.Cert,
    `Geometry.Chart,
    `Geometry.Grid,
    `Geometry.Layouts,
    `Geometry.Line,
    `Geometry.Near,
    `Geometry.Pack,
    `Geometry.Round,
    `Geometry.Support,
    `Geometry.Trees,
    `History.Boundary,
    `History.Compare,
    `History.Floors,
    `History.Force,
    `History.Interpolate,
    `History.Orbit,
    `History.Pair,
    `History.Power,
    `History.Product,
    `History.Round,
    `History.Tokens,
    `History.Unchanged,
    `Precision.Compare,
    `Precision.Required,
    `TokenProof.Arrange,
    `TokenProof.Bounds,
    `TokenProof.Build,
    `TokenProof.Charge,
    `TokenProof.Clones,
    `TokenProof.Congestion,
    `TokenProof.Finish,
    `TokenProof.Flow,
    `TokenProof.FromInput,
    `TokenProof.Ports,
    `TokenProof.Run,
    `TokenProof.Spread,
    `TokenProof.Tuning,
    `TokenProof.Tuple,
    `verification.Contracts, `Gate.Counting, `Release.Fraction]
  let mut total : Nat := 0
  let mut counts : Std.HashMap Name Nat := {}
  for key in roots do
    unless moduleNames.contains key do
      throwError "Module missing {key}"
    counts := counts.insert key 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some key := moduleNames[idx.toNat]? then
        if let some n := counts[key]? then
          counts := counts.insert key (n + 1)
          total := total + 1
          logInfo m!"CHECK {key} {name}"
          let axioms ← Lean.collectAxioms name
          for ax in axioms do
            unless allowed.contains ax do
              throwError "Disallowed axiom {ax} in {name}"
  for key in roots do
    let n := counts.getD key 0
    logInfo m!"MODULE {key} {n}"
  if total == 0 then
    throwError "No declarations checked"
  logInfo m!"Axiom audit passed: {total} declarations in {roots.size} modules. Allowed {allowed}"

#check Review.explicit_main
#print axioms Review.explicit_main
#check Review.explicit_upper
#print axioms Review.explicit_upper
#check Review.explicit_threshold
#print axioms Review.explicit_threshold
#check AuthorReview.essential_main
#print axioms AuthorReview.essential_main
#check AuthorReview.uniform_main
#print axioms AuthorReview.uniform_main
#check AuthorReview.BCE.tip_distance
#print axioms AuthorReview.BCE.tip_distance
#check AuthorReview.BCE.mismatch
#print axioms AuthorReview.BCE.mismatch
#check AuthorReview.BCE.small_preserver
#print axioms AuthorReview.BCE.small_preserver
#check AuthorReview.BCE.restriction_fails
#print axioms AuthorReview.BCE.restriction_fails
#check Final.Exposure.forced
#print axioms Final.Exposure.forced
#check Final.certified
#print axioms Final.certified
#check Final.middle_cut
#print axioms Final.middle_cut
#check Final.windows
#print axioms Final.windows
#check Final.diagonal
#print axioms Final.diagonal
#check Final.obstruction
#print axioms Final.obstruction
#check Final.original_bins
#print axioms Final.original_bins
#check Final.peel
#print axioms Final.peel
#check Final.clone
#print axioms Final.clone
#check Final.recount
#print axioms Final.recount
#check Final.distinct_impossible
#print axioms Final.distinct_impossible
#check Final.mark
#print axioms Final.mark
#check Final.chains
#print axioms Final.chains
#check Final.five
#print axioms Final.five
#check Final.progress
#print axioms Final.progress
#check Final.serve
#print axioms Final.serve
#check Final.purchase
#print axioms Final.purchase
#check Final.by_marking
#print axioms Final.by_marking
#check Extension.big
#print axioms Extension.big
#check Extension.few
#print axioms Extension.few
#check Extension.family_iff_budget
#print axioms Extension.family_iff_budget
#check Extension.pairwise
#print axioms Extension.pairwise
#check Extension.real_range
#print axioms Extension.real_range
#check Extension.subset
#print axioms Extension.subset
#check Extension.rates
#print axioms Extension.rates
#check Extension.clique_pair
#print axioms Extension.clique_pair
#check Extension.clique_subset
#print axioms Extension.clique_subset
#check Extension.linear_barrier
#print axioms Extension.linear_barrier
#check Extension.long_barrier
#print axioms Extension.long_barrier
#check Extension.plateau
#print axioms Extension.plateau
#check Extension.separation
#print axioms Extension.separation
#check Extension.inverse
#print axioms Extension.inverse
#check Extension.affine
#print axioms Extension.affine
#check Extension.literal_layer
#print axioms Extension.literal_layer
#check Extension.lifted_required
#print axioms Extension.lifted_required
#check Extension.missing
#print axioms Extension.missing
#check Extension.full_detour
#print axioms Extension.full_detour
#check Extension.Tokens.incidence_fails
#print axioms Extension.Tokens.incidence_fails
#check Extension.Tokens.round_fails
#print axioms Extension.Tokens.round_fails
#check Extension.Tokens.cannot_assign
#print axioms Extension.Tokens.cannot_assign
#check Extension.Tokens.all_rounds
#print axioms Extension.Tokens.all_rounds
#check Extension.Tokens.intersection
#print axioms Extension.Tokens.intersection
#check Extension.sparse_obstruction
#print axioms Extension.sparse_obstruction
#check Extension.vacuous
#print axioms Extension.vacuous
#check Extension.negative
#print axioms Extension.negative
#check Extension.singleton
#print axioms Extension.singleton
#check Detail.twice
#print axioms Detail.twice
#check Detail.doubled
#print axioms Detail.doubled
#check Detail.both
#print axioms Detail.both
#check Detail.participation
#print axioms Detail.participation
#check Detail.distinct_bounds
#print axioms Detail.distinct_bounds
#check Detail.nodes_exact
#print axioms Detail.nodes_exact
#check Detail.edges_exact
#print axioms Detail.edges_exact
#check Detail.induced
#print axioms Detail.induced
#check Detail.Example.actual_obstruction
#print axioms Detail.Example.actual_obstruction
#check Geometry.Bundle.transfer
#print axioms Geometry.Bundle.transfer
#check Geometry.Grid.expose
#print axioms Geometry.Grid.expose
#check Geometry.Grid.supply
#print axioms Geometry.Grid.supply
#check Geometry.Chart.step
#print axioms Geometry.Chart.step
#check Geometry.Chart.make
#print axioms Geometry.Chart.make
#check Geometry.budget
#print axioms Geometry.budget
#check Geometry.planar
#print axioms Geometry.planar
#check Geometry.spatial
#print axioms Geometry.spatial
#check Geometry.small
#print axioms Geometry.small
#check Geometry.planar_all
#print axioms Geometry.planar_all
#check Geometry.spatial_all
#print axioms Geometry.spatial_all
#check Geometry.families
#print axioms Geometry.families
#check Geometry.uniform
#print axioms Geometry.uniform
#check Geometry.pair_bounds
#print axioms Geometry.pair_bounds
#check Geometry.subset_bounds
#print axioms Geometry.subset_bounds
#check Geometry.barrier
#print axioms Geometry.barrier
#check Consequences.girth
#print axioms Consequences.girth
#check Consequences.lineFamily
#print axioms Consequences.lineFamily
#check Consequences.Upper
#print axioms Consequences.Upper
#check Consequences.exponent
#print axioms Consequences.exponent
#check Consequences.product
#print axioms Consequences.product
#check Consequences.simple_law
#print axioms Consequences.simple_law
#check Consequences.weak_reading
#print axioms Consequences.weak_reading
#check Consequences.terminal_min
#print axioms Consequences.terminal_min
#check Consequences.tracks
#print axioms Consequences.tracks
#check Consequences.pairwise_gain
#print axioms Consequences.pairwise_gain
#check Consequences.gain_rates
#print axioms Consequences.gain_rates
#check Consequences.subset_limit
#print axioms Consequences.subset_limit
#check Consequences.after_amplification
#print axioms Consequences.after_amplification
#check Consequences.window
#print axioms Consequences.window
#check Consequences.sync
#print axioms Consequences.sync
#check Consequences.small_obstruction
#print axioms Consequences.small_obstruction
#check Consequences.allowance
#print axioms Consequences.allowance
#check Consequences.leaf_lift
#print axioms Consequences.leaf_lift
#check Consequences.long_product
#print axioms Consequences.long_product
#check Consequences.naive
#print axioms Consequences.naive
#check Consequences.exactly
#print axioms Consequences.exactly
#check Consequences.incompatible
#print axioms Consequences.incompatible
#check Consequences.comparison
#print axioms Consequences.comparison
#check Consequences.endpoint
#print axioms Consequences.endpoint
#check Consequences.attainable
#print axioms Consequences.attainable
#check TokenProof.split
#print axioms TokenProof.split
#check TokenProof.growth
#print axioms TokenProof.growth
#check TokenProof.doubling
#print axioms TokenProof.doubling
#check TokenProof.one
#print axioms TokenProof.one
#check TokenProof.run
#print axioms TokenProof.run
#check TokenProof.plans
#print axioms TokenProof.plans
#check TokenProof.links
#print axioms TokenProof.links
#check TokenProof.congestion
#print axioms TokenProof.congestion
#check TokenProof.account
#print axioms TokenProof.account
#check TokenProof.distinct
#print axioms TokenProof.distinct
#check TokenProof.missing
#print axioms TokenProof.missing
#check TokenProof.detour
#print axioms TokenProof.detour
#check TokenProof.amplify
#print axioms TokenProof.amplify
#check TokenProof.clones
#print axioms TokenProof.clones
#check TokenProof.prune
#print axioms TokenProof.prune
#check TokenProof.arrange
#print axioms TokenProof.arrange
#check TokenProof.assign
#print axioms TokenProof.assign
#check TokenProof.submul
#print axioms TokenProof.submul
#check TokenProof.lower
#print axioms TokenProof.lower
#check TokenProof.ports_used
#print axioms TokenProof.ports_used
#check TokenProof.build
#print axioms TokenProof.build
#check TokenProof.from_input
#print axioms TokenProof.from_input
#check TokenProof.Adjusted
#print axioms TokenProof.Adjusted
#check TokenProof.finish
#print axioms TokenProof.finish
#check TokenProof.repaired
#print axioms TokenProof.repaired
#check TokenProof.tuning
#print axioms TokenProof.tuning
#check History.Frame
#print axioms History.Frame
#check History.CE
#print axioms History.CE
#check History.pairwise
#print axioms History.pairwise
#check History.Rates
#print axioms History.Rates
#check History.dimensions
#print axioms History.dimensions
#check History.exact_pair
#print axioms History.exact_pair
#check History.pairwise_interval
#print axioms History.pairwise_interval
#check History.unchanged
#print axioms History.unchanged
#check History.same_graph
#print axioms History.same_graph
#check History.same_rates
#print axioms History.same_rates
#check History.recover
#print axioms History.recover
#check History.liftPath
#print axioms History.liftPath
#check History.force
#print axioms History.force
#check History.subset_bound
#print axioms History.subset_bound
#check History.subset_rates
#print axioms History.subset_rates
#check History.above_ce
#print axioms History.above_ce
#check History.one
#print axioms History.one
#check History.ceiling
#print axioms History.ceiling
#check History.frame_vs_clique
#print axioms History.frame_vs_clique

#check Gate.counts
#print axioms Gate.counts
#check Gate.short_count
#print axioms Gate.short_count
#check Gate.collision
#print axioms Gate.collision
#check Gate.aligned_exact
#print axioms Gate.aligned_exact
#check Gate.failure
#print axioms Gate.failure

#check Release.tolerance
#print axioms Release.tolerance
#check Release.assigned
#print axioms Release.assigned
#check Release.completeAt
#print axioms Release.completeAt
#check Release.kept
#print axioms Release.kept
#check Release.retained
#print axioms Release.retained
#check Release.relative
#print axioms Release.relative
#check Release.indexed
#print axioms Release.indexed
#check Release.set_bound
#print axioms Release.set_bound
#check Release.base_size
#print axioms Release.base_size
#check Release.uniform
#print axioms Release.uniform
