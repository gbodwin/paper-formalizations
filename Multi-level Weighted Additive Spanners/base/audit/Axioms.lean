import MLWAS
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    unless (`MLWAS).isPrefixOf m do continue
    if ci.isUnsafe || ci.isPartial then
      unless #[`MLWAS.run._unsafe_rec, `MLWAS.Guarded.run._unsafe_rec, `MLWAS.Continuous.lengths._unsafe_rec].contains name do throwError "Non-total declaration {name}"
      logInfo m!"Compiler auxiliary {name}"
    let axioms ← Lean.collectAxioms name
    for a in axioms do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {name}"
    count := count + 1
  if count == 0 then throwError "Empty audit"
  logInfo m!"Checked {count} declarations, restricted to {allowed}"

#print axioms MLWAS.lemma_one
#print axioms MLWAS.subsetwise
#print axioms MLWAS.corollary_two
#print axioms MLWAS.theorem_four
#print axioms MLWAS.exact_exists
#print axioms MLWAS.star_witness
#print axioms MLWAS.level_factor
#print axioms MLWAS.theorem_five_fallback
#print axioms MLWAS.theorem_six
#print axioms MLWAS.corollary_seven
#print axioms MLWAS.distance_iff
#print axioms MLWAS.printed_size
#print axioms MLWAS.rounds_spec
#print axioms MLWAS.build_rounds
#print axioms MLWAS.Repair.plan_exists
#print axioms MLWAS.Repair.pays
#print axioms MLWAS.Repair.thick
#print axioms MLWAS.Repair.reliable_draw
#print axioms MLWAS.Repair.trial_probability
#print axioms MLWAS.Repair.uniform_five
#print axioms MLWAS.Repair.retry_count
#print axioms MLWAS.Repair.progress
#print axioms MLWAS.Repair.exhausted
#print axioms MLWAS.Repair.outcomes
#print axioms MLWAS.Repair.search_bound
#print axioms MLWAS.Repair.search_five
#print axioms MLWAS.Continuous.pays
#print axioms MLWAS.Continuous.retry_count
#print axioms MLWAS.Continuous.exhausted
#print axioms MLWAS.Continuous.real_five
#print axioms MLWAS.Continuous.depend
#print axioms MLWAS.Continuous.separated_width
#print axioms MLWAS.Continuous.many_times
#print axioms MLWAS.Continuous.capped_five
#print axioms MLWAS.Guarded.bill
#print axioms MLWAS.Guarded.uniform
#print axioms MLWAS.Original.tight
#print axioms MLWAS.Original.original_uniform
#print axioms MLWAS.Continuous.Cube.charged
#print axioms MLWAS.Continuous.Cube.count_bad
#print axioms MLWAS.Continuous.Cube.cover_heavy
#print axioms MLWAS.Continuous.Cube.progress
#print axioms MLWAS.Continuous.Cube.exhausted
#print axioms MLWAS.Continuous.Cube.retry_count
#print axioms MLWAS.Continuous.Cube.result_spec
#print axioms MLWAS.Continuous.Cube.round_cube
#print axioms MLWAS.Continuous.Cube.bound
#print axioms MLWAS.Continuous.Cube.five
#print axioms MLWAS.Continuous.Pack.seed_light
#print axioms MLWAS.Continuous.Pack.counted_trip
#print axioms MLWAS.Continuous.Pack.triple
#print axioms MLWAS.Continuous.Pack.packing
#print axioms MLWAS.Continuous.Pack.solver
#print axioms MLWAS.Continuous.Pack.options_for
#print axioms MLWAS.Continuous.Pack.density
#print axioms MLWAS.Continuous.Pack.few_spec
#print axioms MLWAS.Continuous.Pack.local_bound
#print axioms MLWAS.Continuous.Pack.profile
#print axioms MLWAS.Continuous.Pack.density_test
#print axioms MLWAS.Continuous.Pack.few_levels
#print axioms MLWAS.Continuous.Pack.expensive
#print axioms MLWAS.Continuous.Pack.five
#print axioms MLWAS.Continuous.Cut.residual
#print axioms MLWAS.Continuous.Cut.local_options
#print axioms MLWAS.Continuous.Cut.included
#print axioms MLWAS.Continuous.Cut.charge_eq
#print axioms MLWAS.Continuous.Cut.enough
#print axioms MLWAS.Continuous.Cut.density_bound
#print axioms MLWAS.Continuous.Cut.ratio
#print axioms MLWAS.Continuous.Cut.exists_run
#print axioms MLWAS.Continuous.Cut.total_cost
#print axioms MLWAS.Continuous.Cut.spec
#print axioms MLWAS.Continuous.Cut.mono
#print axioms MLWAS.Continuous.Cut.bound
#print axioms MLWAS.Continuous.Cut.five
#print axioms MLWAS.Continuous.Cut.few_marks
#print axioms MLWAS.Continuous.Cut.local_bound
#print axioms MLWAS.Continuous.Cut.component_price
#print axioms MLWAS.Continuous.Cut.tuned_price
#print axioms MLWAS.Continuous.Cut.layout_cost
#print axioms MLWAS.Continuous.Cut.square_rate
#print axioms MLWAS.Continuous.Cut.layout_rate
#print axioms MLWAS.Continuous.Probe.required
#print axioms MLWAS.Continuous.Probe.step_ok
#print axioms MLWAS.Continuous.Probe.scan_ok
#print axioms MLWAS.Continuous.Probe.start_ok
#print axioms MLWAS.Continuous.Probe.included
#print axioms MLWAS.Continuous.Probe.many
#print axioms MLWAS.Continuous.Probe.density_bound
#print axioms MLWAS.Continuous.Probe.ratio
#print axioms MLWAS.Continuous.Probe.exists_run
#print axioms MLWAS.Continuous.Probe.paid
#print axioms MLWAS.Continuous.Probe.completion
#print axioms MLWAS.Continuous.Probe.solve_spec
#print axioms MLWAS.Continuous.Probe.residual_size
#print axioms MLWAS.Continuous.Probe.prefix_cost
#print axioms MLWAS.Continuous.Probe.valid
#print axioms MLWAS.Continuous.Probe.bill
#print axioms MLWAS.Continuous.Probe.profile
#print axioms MLWAS.Continuous.Probe.budget
#print axioms MLWAS.Continuous.Probe.rate
#print axioms MLWAS.Continuous.Probe.five
#print axioms MLWAS.Continuous.Probe.exact
#print axioms MLWAS.Continuous.Probe.mixed
#print axioms MLWAS.Continuous.Probe.rigid
