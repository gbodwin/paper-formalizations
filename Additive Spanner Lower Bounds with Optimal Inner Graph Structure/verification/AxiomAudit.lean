import OptimalInner
import Lean.Util.CollectAxioms

/- Check all declarations by defining module. Private and generated declarations
   count even when the declaration name has a different namespace. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some mod := modules[idx.toNat]? then
        if (`OptimalInner).isPrefixOf mod then
          count := count + 1
          seen := seen.insert mod
          for ax in ← Lean.collectAxioms name do
            unless allowed.contains ax do
              throwError "Dependency {ax} in {name} from {mod} is outside the permitted set"
  if count == 0 then throwError "No paper declarations were audited"
  for mod in seen.toList do
    logInfo m!"Checked declarations from {mod}"
  logInfo m!"Recursive axiom check passed for {count} declarations in {seen.size} modules"

#print axioms OptimalInner.Geometry.lemma_4_3
#print axioms OptimalInner.Band.matched
#print axioms OptimalInner.Band.counts
#print axioms OptimalInner.Expansion.Routes.budget
#print axioms OptimalInner.Core.exit_seed
#print axioms OptimalInner.Core.shortest_grid
#print axioms OptimalInner.Core.matched_route
#print axioms OptimalInner.Core.factor_shortest
#print axioms OptimalInner.Core.private_count
#print axioms OptimalInner.Outer.unique_shortest
#print axioms OptimalInner.Outer.claim_4_5
#print axioms OptimalInner.Outer.survives
#print axioms OptimalInner.Outer.retained_shortest
#print axioms OptimalInner.Outer.count_undirected
#print axioms OptimalInner.Outer.lower
#print axioms OptimalInner.Outer.theorem_4_1
#print axioms OptimalInner.Stripe.separation
#print axioms OptimalInner.Stripe.theorem_6_6
#print axioms OptimalInner.Move.far_sink
#print axioms OptimalInner.Move.same_pair
#print axioms OptimalInner.Move.charge_bound
#print axioms OptimalInner.Move.telescope
#print axioms OptimalInner.Product.assignment_exists
#print axioms OptimalInner.Product.claim_6_8
#print axioms OptimalInner.Product.private_visits
#print axioms OptimalInner.Product.private_budget
#print axioms OptimalInner.Product.twice_budget
#print axioms OptimalInner.Core.boxEquiv
#print axioms OptimalInner.Core.grid_path
#print axioms OptimalInner.Tree.node_count
#print axioms OptimalInner.Tree.root_path
#print axioms OptimalInner.Tree.unique
#print axioms OptimalInner.Tree.separated
#print axioms OptimalInner.Clique.claim_5_1
#print axioms OptimalInner.Clique.claim_5_2
#print axioms OptimalInner.Clique.project
#print axioms OptimalInner.Clique.detour
#print axioms OptimalInner.Clique.scale
#print axioms OptimalInner.Attach.excursion
#print axioms OptimalInner.Attach.claim_A_6
#print axioms OptimalInner.Attach.realization
#print axioms OptimalInner.Attach.claim_A_9
#print axioms OptimalInner.Attach.all_pairs
#print axioms OptimalInner.Attach.claim_A_7
#print axioms OptimalInner.Attach.pair_iff
#print axioms OptimalInner.Attach.no_loop
#print axioms OptimalInner.Attach.edge_upper
#print axioms OptimalInner.Attach.edge_lower
#print axioms OptimalInner.Attach.tree_not_grid
#print axioms OptimalInner.Attach.port_counts
#print axioms OptimalInner.Attach.block_size
#print axioms OptimalInner.Attach.partition
#print axioms OptimalInner.Attach.complete_blocks
#print axioms OptimalInner.Attach.matched_lengths
#print axioms OptimalInner.Attach.core_at
#print axioms OptimalInner.Attach.claim_A_10
#print axioms OptimalInner.Attach.detour
#print axioms OptimalInner.Attach.depth_bounds
#print axioms OptimalInner.Attach.cardinalities
#print axioms OptimalInner.Attach.distance_bounds
#print axioms OptimalInner.Pipe.Bundle.traverse
#print axioms OptimalInner.Pipe.Bundle.contract
#print axioms OptimalInner.Pipe.Bundle.count
#print axioms OptimalInner.Pipe.Bundle.loopless
#print axioms OptimalInner.Pipe.Log.of_travel
#print axioms OptimalInner.Pipe.Log.discount
#print axioms OptimalInner.Pipe.Log.restrict
#print axioms OptimalInner.Pipe.reduce
#print axioms OptimalInner.Pipe.pack
#print axioms OptimalInner.Pipe.internal_cost
#print axioms OptimalInner.Pipe.single_of_ports
#print axioms OptimalInner.Pipe.Over.projected
#print axioms OptimalInner.Pipe.Over.discounted
#print axioms OptimalInner.Pipe.Over.recover
#print axioms OptimalInner.Clique.projection
#print axioms OptimalInner.Clique.lift_path
#print axioms OptimalInner.Clique.contraction_detour
#print axioms OptimalInner.Clique.contraction_budget
#print axioms OptimalInner.Weighted.edge_bound
#print axioms OptimalInner.Pipe.expansions
#print axioms OptimalInner.Pipe.expand_route
#print axioms OptimalInner.Clique.lemma_5_4
#print axioms OptimalInner.Clique.graph_order
#print axioms OptimalInner.Clique.true_order
#print axioms OptimalInner.Clique.fixed_budget
#print axioms OptimalInner.Clique.lemma_5_3
#print axioms OptimalInner.Obstacle.over
#print axioms OptimalInner.Obstacle.aligned
#print axioms OptimalInner.Obstacle.pruned_info
#print axioms OptimalInner.Obstacle.graph
#print axioms OptimalInner.Obstacle.order_exact
#print axioms OptimalInner.Obstacle.order_upper
#print axioms OptimalInner.Obstacle.inner_walk
#print axioms OptimalInner.Obstacle.segment
#print axioms OptimalInner.Obstacle.private_product
#print axioms OptimalInner.Obstacle.localize
#print axioms OptimalInner.Obstacle.price_missing
#print axioms OptimalInner.Obstacle.exact_crossings
#print axioms OptimalInner.Obstacle.same_cost
#print axioms OptimalInner.theorem_1_5
#print axioms OptimalInner.Obstacle.many_missing
#print axioms OptimalInner.Obstacle.transfer
#print axioms OptimalInner.Move.entries_valid
#print axioms OptimalInner.Obstacle.rigidity
#print axioms OptimalInner.Obstacle.choose_scale
#print axioms OptimalInner.Obstacle.growth
#print axioms OptimalInner.Obstacle.fixed_budget
#print axioms OptimalInner.theorem_1_3
#print axioms OptimalInner.Obstacle.density
#print axioms OptimalInner.Obstacle.count_above
#print axioms OptimalInner.Obstacle.count_below
#print axioms OptimalInner.Attach.private_bounds
#print axioms OptimalInner.theorem_1_3_finite
#print axioms OptimalInner.theorem_1_5_finite
#print axioms OptimalInner.Stripe.claim_6_5
#print axioms OptimalInner.Move.claim_7_13
#print axioms OptimalInner.Move.claim_7_7
#print axioms OptimalInner.Obstacle.claim_7_17
#print axioms OptimalInner.Obstacle.claim_7_18
#print axioms OptimalInner.Obstacle.lemma_7_19
#print axioms OptimalInner.Weighted.normalize
#print axioms OptimalInner.Clique.real_threshold
#print axioms OptimalInner.Table5.table5
#print axioms OptimalInner.Obstacle.theorem_6_9_2
#print axioms OptimalInner.Obstacle.theorem_6_9
#print axioms OptimalInner.Obstacle.full_cover
#print axioms OptimalInner.Pipe.marked_reduction
#print axioms OptimalInner.Cuts.claim_7_2
#print axioms OptimalInner.Obstacle.claim_7_15
#print axioms OptimalInner.Obstacle.original_7_17
#print axioms OptimalInner.Obstacle.original_7_18
#print axioms OptimalInner.Obstacle.original_7_19
