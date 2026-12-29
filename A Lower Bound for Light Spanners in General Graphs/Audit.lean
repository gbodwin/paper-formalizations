import BodwinFlics.Rigidity
import BodwinFlics.Statements
import BodwinFlics.Exponents
import BodwinFlics.CycleCount
import BodwinFlics.Weighted
import BodwinFlics.EndpointCount
import BodwinFlics.IncidenceSampling
import BodwinFlics.Survival
import BodwinFlics.Spanning
import BodwinFlics.Pruning
import BodwinFlics.Nonintegral
import BodwinFlics.Clusters
import BodwinFlics.Embedding
import BodwinFlics.Projection
import BodwinFlics.Complement
import BodwinFlics.CycleProjection
import BodwinFlics.Incidences
import BodwinFlics.EventBounds
import BodwinFlics.FixedProjection
import BodwinFlics.Construction
import BodwinFlics.Bipartition
import BodwinFlics.Core
import BodwinFlics.Buckets
import BodwinFlics.Split
import BodwinFlics.Regularize
import BodwinFlics.SourceFamily
import BodwinFlics.Sizes
import BodwinFlics.Parameters
import BodwinFlics.Main
import BodwinFlics.Circuit
import BodwinFlics.ChordUniqueness
import BodwinFlics.LiftedCycles
import BodwinFlics.Expected
import BodwinFlics.GeneralCycles
import BodwinFlics.Cutoff
import BodwinFlics.GeneralConstruction
import BodwinFlics.FiniteOrders
import BodwinFlics.Comparison
import BodwinFlics.StatementCheck
import BodwinFlics.Arcs
import BodwinFlics.LiftPath
import BodwinFlics.Realization
import BodwinFlics.Technical
import BodwinFlics.Fidelity
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for root in #[`BodwinFlics, `LightSpanners, `VFTSpanners] do
    let mut total : Nat := 0
    for (name, _) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? name then
        if let some m := modules[idx.toNat]? then
          if root.isPrefixOf m then
            total := total + 1
            let deps ← Lean.collectAxioms name
            for ax in deps do
              unless allowed.contains ax do
                throwError "Forbidden axiom {ax} in {name}"
    if total == 0 then throwError "Missing {root}"
    logInfo m!"Axiom audit passed for {total} declarations from {root}. Allowed axioms {allowed}."

#check BodwinFlics.theorem6_exists
#print axioms BodwinFlics.theorem6_exists
#check BodwinFlics.theorem6_rigid
#print axioms BodwinFlics.theorem6_rigid
#check BodwinFlics.theorem1
#print axioms BodwinFlics.theorem1
#check BodwinFlics.gc_one
#print axioms BodwinFlics.gc_one
#check BodwinFlics.lower_of_girth
#print axioms BodwinFlics.lower_of_girth
#check BodwinFlics.corollary5_of_lower
#print axioms BodwinFlics.corollary5_of_lower
#check BodwinFlics.three_spanners_of_reduction
#print axioms BodwinFlics.three_spanners_of_reduction
#check BodwinFlics.lemma10_edge_count
#print axioms BodwinFlics.lemma10_edge_count
#check BodwinFlics.strict_gap_of_girth
#print axioms BodwinFlics.strict_gap_of_girth
#check BodwinFlics.corollary8_strict_of_reduction
#print axioms BodwinFlics.corollary8_strict_of_reduction
#check BodwinFlics.lemma13
#print axioms BodwinFlics.lemma13
#check BodwinFlics.restriction_count
#print axioms BodwinFlics.restriction_count
#check BodwinFlics.lemma13_global
#print axioms BodwinFlics.lemma13_global
#check BodwinFlics.lemma14_count
#print axioms BodwinFlics.lemma14_count
#check BodwinFlics.survivors
#print axioms BodwinFlics.survivors
#check BodwinFlics.spanning_length
#print axioms BodwinFlics.spanning_length
#check BodwinFlics.lemma11
#print axioms BodwinFlics.lemma11
#check BodwinFlics.pruned_girth
#print axioms BodwinFlics.pruned_girth
#check BodwinFlics.after_deletion
#print axioms BodwinFlics.after_deletion
#check BodwinFlics.corollary8_nonintegral
#print axioms BodwinFlics.corollary8_nonintegral
#check BodwinFlics.short_arc
#print axioms BodwinFlics.short_arc
#check BodwinFlics.liftEdge_inj
#print axioms BodwinFlics.liftEdge_inj
#check BodwinFlics.chords_card
#print axioms BodwinFlics.chords_card
#check BodwinFlics.valid_chords
#print axioms BodwinFlics.valid_chords
#check BodwinFlics.project_walk
#print axioms BodwinFlics.project_walk
#check BodwinFlics.project_cycle
#print axioms BodwinFlics.project_cycle
#check BodwinFlics.lemma12
#print axioms BodwinFlics.lemma12
#check BodwinFlics.cycle_incidence
#print axioms BodwinFlics.cycle_incidence
#check BodwinFlics.lemma13_cycle
#print axioms BodwinFlics.lemma13_cycle
#check BodwinFlics.lemma14_cycles
#print axioms BodwinFlics.lemma14_cycles
#check BodwinFlics.fixed_projection
#print axioms BodwinFlics.fixed_projection
#check BodwinFlics.deletion_bound
#print axioms BodwinFlics.deletion_bound
#check BodwinFlics.retains_half
#print axioms BodwinFlics.retains_half
#check BodwinFlics.finite_construction
#print axioms BodwinFlics.finite_construction
#check BodwinFlics.dense_cut
#print axioms BodwinFlics.dense_cut
#check BodwinFlics.retained_core
#print axioms BodwinFlics.retained_core
#check BodwinFlics.split_girth
#print axioms BodwinFlics.split_girth
#check BodwinFlics.split_degree
#print axioms BodwinFlics.split_degree
#check BodwinFlics.regularize
#print axioms BodwinFlics.regularize
#check BodwinFlics.lemma10_family
#print axioms BodwinFlics.lemma10_family
#check BodwinFlics.integral_bracket
#print axioms BodwinFlics.integral_bracket
#check BodwinFlics.integral_scale
#print axioms BodwinFlics.integral_scale
#check BodwinFlics.light_from_parameters
#print axioms BodwinFlics.light_from_parameters
#check BodwinFlics.capacity_param
#print axioms BodwinFlics.capacity_param
#check BodwinFlics.cutoff_param
#print axioms BodwinFlics.cutoff_param
#check BodwinFlics.girth_construction
#print axioms BodwinFlics.girth_construction
#check BodwinFlics.theorem4
#print axioms BodwinFlics.theorem4
#check BodwinFlics.corollary5
#print axioms BodwinFlics.corollary5
#check BodwinFlics.three_spanners
#print axioms BodwinFlics.three_spanners
#check BodwinFlics.corollary8_strict
#print axioms BodwinFlics.corollary8_strict
#check BodwinFlics.corollary8
#print axioms BodwinFlics.corollary8
#check BodwinFlics.circuit_short
#print axioms BodwinFlics.circuit_short
#check BodwinFlics.projection_of_complement
#print axioms BodwinFlics.projection_of_complement
#check BodwinFlics.chords_determine
#print axioms BodwinFlics.chords_determine
#check BodwinFlics.mem_lifted
#print axioms BodwinFlics.mem_lifted
#check BodwinFlics.actual_count
#print axioms BodwinFlics.actual_count
#check BodwinFlics.lemma14
#print axioms BodwinFlics.lemma14
#check BodwinFlics.general_projection
#print axioms BodwinFlics.general_projection
#check BodwinFlics.general_deletions
#print axioms BodwinFlics.general_deletions
#check BodwinFlics.expected_all
#print axioms BodwinFlics.expected_all
#check BodwinFlics.factorial_root
#print axioms BodwinFlics.factorial_root
#check BodwinFlics.cutoff_of_regime
#print axioms BodwinFlics.cutoff_of_regime
#check BodwinFlics.all_cutoffs
#print axioms BodwinFlics.all_cutoffs
#check BodwinFlics.regime_output
#print axioms BodwinFlics.regime_output
#check BodwinFlics.general_construction
#print axioms BodwinFlics.general_construction
#check BodwinFlics.lemma11_scale
#print axioms BodwinFlics.lemma11_scale
#check BodwinFlics.unit_tree
#print axioms BodwinFlics.unit_tree
#check BodwinFlics.corollary5_all_nontrivial_orders
#print axioms BodwinFlics.corollary5_all_nontrivial_orders
#check BodwinFlics.strict_gap_even
#print axioms BodwinFlics.strict_gap_even
#check BodwinFlics.unbounded_epsilon
#print axioms BodwinFlics.unbounded_epsilon
#check BodwinFlics.comparison_inverse
#print axioms BodwinFlics.comparison_inverse
#check BodwinFlics.comparison_constant
#print axioms BodwinFlics.comparison_constant
#check BodwinFlics.girth_induction
#print axioms BodwinFlics.girth_induction
#check BodwinFlics.theorem4_distance
#print axioms BodwinFlics.theorem4_distance
#check BodwinFlics.corollary5_distance
#print axioms BodwinFlics.corollary5_distance
#check BodwinFlics.direct_arc
#print axioms BodwinFlics.direct_arc
#check BodwinFlics.direct_shortest
#print axioms BodwinFlics.direct_shortest
#check BodwinFlics.lift_path
#print axioms BodwinFlics.lift_path
#check BodwinFlics.realized_eq
#print axioms BodwinFlics.realized_eq
#check BodwinFlics.lemma13_realized
#print axioms BodwinFlics.lemma13_realized
#check BodwinFlics.theorem3_of_theorem15
#print axioms BodwinFlics.theorem3_of_theorem15
#check BodwinFlics.scale_eventually_lt_one
#print axioms BodwinFlics.scale_eventually_lt_one
#check BodwinFlics.step_all_epsilon
#print axioms BodwinFlics.step_all_epsilon
#check BodwinFlics.step_full_inverse
#print axioms BodwinFlics.step_full_inverse
#check BodwinFlics.theorem9_step
#print axioms BodwinFlics.theorem9_step
#check BodwinFlics.theorem9_with_base
#print axioms BodwinFlics.theorem9_with_base
#check BodwinFlics.theorem9
#print axioms BodwinFlics.theorem9
#check BodwinFlics.girth_spanner_equivalence
#print axioms BodwinFlics.girth_spanner_equivalence
#check BodwinFlics.unit_lower_bound
#print axioms BodwinFlics.unit_lower_bound
#check BodwinFlics.corollary5_positive_orders
#print axioms BodwinFlics.corollary5_positive_orders
#check BodwinFlics.lemma10_uniform
#print axioms BodwinFlics.lemma10_uniform
#check BodwinFlics.lemma14_from_regime
#print axioms BodwinFlics.lemma14_from_regime
#check BodwinFlics.lemma11_uniform
#print axioms BodwinFlics.lemma11_uniform
#check BodwinFlics.variable_parameters
#print axioms BodwinFlics.variable_parameters
#check BodwinFlics.cutoff_exponent
#print axioms BodwinFlics.cutoff_exponent
#check BodwinFlics.slowly_growing
#print axioms BodwinFlics.slowly_growing
#check BodwinFlics.connected_extremizer
#print axioms BodwinFlics.connected_extremizer
#check BodwinFlics.unweighted_family
#print axioms BodwinFlics.unweighted_family
#check BodwinFlics.epsilon_necessary
#print axioms BodwinFlics.epsilon_necessary
#check BodwinFlics.embedding_weight
#print axioms BodwinFlics.embedding_weight
