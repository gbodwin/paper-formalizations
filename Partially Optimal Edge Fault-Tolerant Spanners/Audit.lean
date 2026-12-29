import PartialEFT
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`PartialEFT] do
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

#print axioms PartialEFT.Graph.main
#print axioms PartialEFT.Graph.theorem14
#print axioms PartialEFT.Graph.theorem16_size
#print axioms PartialEFT.Graph.theorem41
#print axioms PartialEFT.Graph.lemma31
#print axioms PartialEFT.Graph.lemma32
#print axioms PartialEFT.Graph.lemma42
#print axioms PartialEFT.Graph.lemma43
#print axioms PartialEFT.Graph.lemma44
#print axioms PartialEFT.Graph.lemma45
#print axioms PartialEFT.Graph.lemma46
#print axioms PartialEFT.Incidence.corollaryB3
#print axioms PartialEFT.Incidence.lemmaB4
#print axioms PartialEFT.Incidence.forced
#print axioms PartialEFT.Incidence.theoremB1
#print axioms PartialEFT.Incidence.theorem21
#print axioms PartialEFT.algorithm
#print axioms PartialEFT.Graph.search_yes
#print axioms PartialEFT.Graph.search_no
#print axioms PartialEFT.Graph.theorem16
#print axioms PartialEFT.Graph.polynomial
#print axioms PartialEFT.isolate
#print axioms PartialEFT.linear_term
#print axioms PartialEFT.repeated_deletion
#print axioms PartialEFT.dependent
#print axioms PartialEFT.literal_fails
#print axioms PartialEFT.Incidence.fullB3
#print axioms PartialEFT.Incidence.joint21
#print axioms PartialEFT.Meter.execute_value
#print axioms PartialEFT.Meter.execute_cost
#print axioms PartialEFT.Meter.degree_six
#print axioms PartialEFT.Meter.costed
#print axioms PartialEFT.Meter.costed_all
#print axioms PartialEFT.Meter.costed_nat
#print axioms PartialEFT.Graph.printed₁
#print axioms PartialEFT.Graph.printed₂
#print axioms PartialEFT.Graph.both
#print axioms PartialEFT.Incidence.fixedCopies
#print axioms PartialEFT.Incidence.selectExact
#print axioms PartialEFT.Incidence.crossing
#print axioms PartialEFT.Incidence.smaller
#print axioms PartialEFT.Incidence.prescribed

#print axioms PartialEFT.Incidence.fromB2
#print axioms PartialEFT.Incidence.normalize
#print axioms PartialEFT.Incidence.rooted_girth
#print axioms PartialEFT.Incidence.Layers.lines
#print axioms PartialEFT.Incidence.order_counts
#print axioms PartialEFT.Incidence.order_data
#print axioms PartialEFT.Incidence.Geometry.ree
#print axioms PartialEFT.Graph.pad_dist
#print axioms PartialEFT.Incidence.quartic
#print axioms PartialEFT.Incidence.pickScale
#print axioms PartialEFT.Incidence.size_bracket
#print axioms PartialEFT.Incidence.atScale
#print axioms PartialEFT.Incidence.exact_order
#print axioms PartialEFT.Suzuki.binary_card
#print axioms PartialEFT.Suzuki.full_power
#print axioms PartialEFT.Suzuki.twist_apply
#print axioms PartialEFT.Suzuki.twist_inv
#print axioms PartialEFT.Suzuki.Twist.fixed
#print axioms PartialEFT.Suzuki.Twist.no_shift
#print axioms PartialEFT.Suzuki.Twist.norm_zero
#print axioms PartialEFT.Suzuki.Twist.difference
#print axioms PartialEFT.Suzuki.Twist.reverse_norm
#print axioms PartialEFT.Suzuki.Twist.secant
#print axioms PartialEFT.Suzuki.Twist.skew
#print axioms PartialEFT.Suzuki.Twist.no_third
#print axioms PartialEFT.Suzuki.Twist.unique_ray
#print axioms PartialEFT.Suzuki.Twist.parameter
#print axioms PartialEFT.Suzuki.Twist.decode
#print axioms PartialEFT.Suzuki.Twist.pair_unique
#print axioms PartialEFT.Suzuki.Twist.unique_vec
#print axioms PartialEFT.Suzuki.Twist.complete_line
#print axioms PartialEFT.Suzuki.Twist.incident
#print axioms PartialEFT.Suzuki.direction_count
#print axioms PartialEFT.Suzuki.cone_count
#print axioms PartialEFT.Suzuki.Chart.apex_degree
#print axioms PartialEFT.Suzuki.Chart.generator_degree
#print axioms PartialEFT.Suzuki.extend
#print axioms PartialEFT.Suzuki.flags_order
#print axioms PartialEFT.Suzuki.from_orbits
#print axioms PartialEFT.Suzuki.Twist.shift_norm
#print axioms PartialEFT.Suzuki.Twist.scale_norm
#print axioms PartialEFT.Suzuki.Twist.dial
#print axioms PartialEFT.Suzuki.Twist.torus_ray
#print axioms PartialEFT.Suzuki.Twist.flip_ray
#print axioms PartialEFT.Suzuki.Twist.sound
#print axioms PartialEFT.Suzuki.Twist.dilation
#print axioms PartialEFT.Suzuki.Twist.translate
#print axioms PartialEFT.Suzuki.Twist.every_ray
#print axioms PartialEFT.Suzuki.Twist.orbit_eq
#print axioms PartialEFT.Suzuki.Apartment.neighbors
#print axioms PartialEFT.Suzuki.Apartment.cover
#print axioms PartialEFT.Suzuki.Apartment.descend
#print axioms PartialEFT.Suzuki.Apartment.grading
#print axioms PartialEFT.Suzuki.Apartment.gradingAt
#print axioms PartialEFT.Suzuki.Apartment.girth
#print axioms PartialEFT.Suzuki.Apartment.certified
#print axioms PartialEFT.Suzuki.Wilson.root_table
#print axioms PartialEFT.Suzuki.Wilson.mirror_table
#print axioms PartialEFT.Suzuki.Wilson.path_table
#print axioms PartialEFT.Suzuki.Wilson.reflTrack
#print axioms PartialEFT.Suzuki.Wilson.positiveTrack
#print axioms PartialEFT.Suzuki.Wilson.height_move
#print axioms PartialEFT.Suzuki.Wilson.base_height
#print axioms PartialEFT.Suzuki.Wilson.Data.track
#print axioms PartialEFT.Suzuki.Wilson.Data.rank
#print axioms PartialEFT.Suzuki.Wilson.Data.apartment
#print axioms PartialEFT.Suzuki.Wilson.Data.girth
#print axioms PartialEFT.Suzuki.Wilson.compatible
#print axioms PartialEFT.Suzuki.Wilson.geometry
#print axioms PartialEFT.Suzuki.Wilson.Lifts.point
#print axioms PartialEFT.Suzuki.Wilson.Lifts.pencil
#print axioms PartialEFT.Suzuki.Wilson.Lifts.factor
#print axioms PartialEFT.Suzuki.Wilson.Lifts.data
#print axioms PartialEFT.Suzuki.Wilson.from_lifts
#print axioms PartialEFT.Suzuki.Return.same
#print axioms PartialEFT.Suzuki.Return.pull_row
#print axioms PartialEFT.Suzuki.Return.verified
#print axioms PartialEFT.Suzuki.Return.preserve
#print axioms PartialEFT.Suzuki.Return.equations
#print axioms PartialEFT.Suzuki.Return.return_word
#print axioms PartialEFT.Suzuki.Return.stabilizer
#print axioms PartialEFT.Suzuki.Return.no_extra
#print axioms PartialEFT.Suzuki.Return.all_planes
#print axioms PartialEFT.Suzuki.Return.closed
#print axioms PartialEFT.Suzuki.Return.binary_closed
#print axioms PartialEFT.Suzuki.Return.binary_regular
#print axioms PartialEFT.Suzuki.Return.generators
#print axioms PartialEFT.Suzuki.Return.right_factor
#print axioms PartialEFT.Suzuki.Return.left_factor
#print axioms PartialEFT.Suzuki.Return.actionData
#print axioms PartialEFT.Suzuki.Return.octagon
#print axioms PartialEFT.Suzuki.Return.family
#print axioms PartialEFT.Suzuki.Return.ree_tits
#print axioms PartialEFT.Suzuki.Return.exact_lower
#print axioms PartialEFT.Incidence.theoremB2
#print axioms PartialEFT.Incidence.lower21
#print axioms PartialEFT.Incidence.budget21
#print axioms PartialEFT.Incidence.small_order
#print axioms PartialEFT.Incidence.all_orders
#print axioms PartialEFT.Incidence.saturated
#print axioms PartialEFT.Incidence.capacity
#print axioms PartialEFT.Incidence.dense_limit
#print axioms PartialEFT.Incidence.linear_limit
#print axioms PartialEFT.Incidence.sharpB1
#print axioms PartialEFT.Incidence.sharp21
#print axioms PartialEFT.Graph.prefix_bound
#print axioms PartialEFT.Graph.overview_iff
#print axioms PartialEFT.Graph.same_scan
#print axioms PartialEFT.Graph.triangle_survives
#print axioms PartialEFT.Structural.attained
#print axioms PartialEFT.Structural.maximal
#print axioms PartialEFT.Structural.high_iff
#print axioms PartialEFT.Structural.hard_seven
#print axioms PartialEFT.Structural.choose
#print axioms PartialEFT.Structural.cancel_scale
#print axioms PartialEFT.Structural.absorb
#print axioms PartialEFT.Structural.implication
#print axioms PartialEFT.Structural.seven
#print axioms PartialEFT.Structural.rounded
#print axioms PartialEFT.Structural.via_moore
#print axioms PartialEFT.Structural.vertex_implication
#print axioms PartialEFT.Graph.Simple.trail
#print axioms PartialEFT.Graph.Projects.subcycle
#print axioms PartialEFT.Graph.Projects.strong
#print axioms PartialEFT.Graph.handshake
#print axioms PartialEFT.Graph.new_stars
#print axioms PartialEFT.Graph.Splits.projects
#print axioms PartialEFT.Graph.large_limit
#print axioms PartialEFT.Graph.increases
#print axioms PartialEFT.Graph.terminate
#print axioms PartialEFT.Graph.degree_normalization
#print axioms PartialEFT.Graph.color_fibers
#print axioms PartialEFT.Graph.total_drawn
#print axioms PartialEFT.Graph.delete_charge
#print axioms PartialEFT.Graph.remaining_iff
#print axioms PartialEFT.Graph.census_le
#print axioms PartialEFT.Graph.alpha_bound
#print axioms PartialEFT.Graph.three_mean
#print axioms PartialEFT.Graph.two_mean
#print axioms PartialEFT.Graph.lemma44_direct
#print axioms PartialEFT.Graph.direct_combine
#print axioms PartialEFT.Graph.prune_both
#print axioms PartialEFT.Graph.split_arithmetic
#print axioms PartialEFT.Graph.theorem41_split
#print axioms PartialEFT.Graph.both_split
#print axioms PartialEFT.Graph.sampled_strong
#print axioms PartialEFT.Incidence.polygon_iff
#print axioms PartialEFT.Incidence.copied_side
#print axioms PartialEFT.Incidence.copied_counts
