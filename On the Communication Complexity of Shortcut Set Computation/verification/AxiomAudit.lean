import ShortcutComm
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
        if (`ShortcutComm).isPrefixOf mod then
          count := count + 1
          seen := seen.insert mod
          for ax in ← Lean.collectAxioms name do
            unless allowed.contains ax do
              throwError "Dependency {ax} in {name} from {mod} is outside the permitted set"
  if count == 0 then throwError "No paper declarations were audited"
  for mod in seen.toList do
    logInfo m!"Checked declarations from {mod}"
  logInfo m!"Recursive axiom check passed for {count} declarations in {seen.size} modules"

#print axioms ShortcutComm.Protocol.edge_width
#print axioms ShortcutComm.Protocol.cost_exchange
#print axioms ShortcutComm.Valid.reach_eq
#print axioms ShortcutComm.BFS.bfsOut_spec
#print axioms ShortcutComm.BFS.bfsIn_spec
#print axioms ShortcutComm.PathBFS.pathBFS_spec
#print axioms ShortcutComm.PathBFS.pathBFS_bits
#print axioms ShortcutComm.Small.small_spec
#print axioms ShortcutComm.retune_spec
#print axioms ShortcutComm.Labels.Fixed.threshold
#print axioms ShortcutComm.Labels.no_path
#print axioms ShortcutComm.Labels.broadcast_spec
#print axioms ShortcutComm.Labels.init_spec
#print axioms ShortcutComm.Labels.mark_spec
#print axioms ShortcutComm.Labels.extract_spec
#print axioms ShortcutComm.Cover.collect_spec
#print axioms ShortcutComm.Cover.pathCover_spec
#print axioms ShortcutComm.Cover.Result.definition6
#print axioms ShortcutComm.TwoHop.build_spec
#print axioms ShortcutComm.Initial.spec
#print axioms ShortcutComm.Connectors.gather_bits
#print axioms ShortcutComm.Connectors.gather_spec
#print axioms ShortcutComm.Connectors.edges_card
#print axioms ShortcutComm.Connectors.Data.covers
#print axioms ShortcutComm.Trace.uncovered
#print axioms ShortcutComm.Hops.at_most_three
#print axioms ShortcutComm.Hops.sizes
#print axioms ShortcutComm.Hops.shortcut
#print axioms ShortcutComm.Sampling.avoid
#print axioms ShortcutComm.Sampling.miss
#print axioms ShortcutComm.Chance.forall_finite
#print axioms ShortcutComm.Algorithm.pair
#print axioms ShortcutComm.Algorithm.valid
#print axioms ShortcutComm.Algorithm.size_run
#print axioms ShortcutComm.Algorithm.bit_arithmetic
#print axioms ShortcutComm.Algorithm.bounded_dag
#print axioms ShortcutComm.Capped.capped_spec
#print axioms ShortcutComm.Capped.count_iff
#print axioms ShortcutComm.Capped.find_spec
#print axioms ShortcutComm.Bypass.Invariant.extend
#print axioms ShortcutComm.Bypass.preserve
#print axioms ShortcutComm.Bypass.reduce_spec
#print axioms ShortcutComm.Lift.sound
#print axioms ShortcutComm.Lift.size_extra
#print axioms ShortcutComm.Lift.expand
#print axioms ShortcutComm.Lift.valid
#print axioms ShortcutComm.Chance.Bound.mix
#print axioms ShortcutComm.Dags.prepare_spec
#print axioms ShortcutComm.Dags.dag_spec
#print axioms ShortcutComm.SCC.Partition.same
#print axioms ShortcutComm.SCC.stars_lt
#print axioms ShortcutComm.SCC.diameter
#print axioms ShortcutComm.SCC.lift
#print axioms ShortcutComm.SCC.poll_spec
#print axioms ShortcutComm.SCC.OK.pop
#print axioms ShortcutComm.SCC.OK.contract
#print axioms ShortcutComm.SCC.respond_spec
#print axioms ShortcutComm.SCC.scc_spec
#print axioms ShortcutComm.Upper.high
#print axioms ShortcutComm.Upper.envelope
#print axioms ShortcutComm.Upper.small_spec
#print axioms ShortcutComm.Upper.large_spec
#print axioms ShortcutComm.upper
#print axioms ShortcutComm.Paths.Free.noDetour
#print axioms ShortcutComm.Paths.System.disjoint
#print axioms ShortcutComm.Paths.System.card
#print axioms ShortcutComm.Paths.System.only_path
#print axioms ShortcutComm.Paths.System.forced
#print axioms ShortcutComm.Paths.System.intact
#print axioms ShortcutComm.Paths.System.test
#print axioms ShortcutComm.Paths.bob_spec
#print axioms ShortcutComm.Paths.reduce_cost
#print axioms ShortcutComm.Paths.reduce_correct
#print axioms ShortcutComm.Paths.reduce_dag
#print axioms ShortcutComm.Info.log_upper
#print axioms ShortcutComm.Info.prediction
#print axioms ShortcutComm.Info.label_rect
#print axioms ShortcutComm.Info.total_signal
#print axioms ShortcutComm.Info.mass_bias
#print axioms ShortcutComm.Info.rank_one
#print axioms ShortcutComm.Info.mass_gap
#print axioms ShortcutComm.Info.deterministic
#print axioms ShortcutComm.Paths.reduce_law
#print axioms ShortcutComm.Info.separation
#print axioms ShortcutComm.Info.information
#print axioms ShortcutComm.disjLower
#print axioms ShortcutComm.Grid.Layout.noDetour
#print axioms ShortcutComm.Grid.Layout.system
#print axioms ShortcutComm.Grid.Layout.size
#print axioms ShortcutComm.Grid.scales
#print axioms ShortcutComm.Grid.budgets
#print axioms ShortcutComm.single_system
#print axioms ShortcutComm.bridgeSystems
#print axioms ShortcutComm.Budget.target_eq
#print axioms ShortcutComm.Budget.round
#print axioms ShortcutComm.Budget.large_system
#print axioms ShortcutComm.pathInput
#print axioms ShortcutComm.cost_subtract
#print axioms ShortcutComm.lower_dag
#print axioms ShortcutComm.lower
#print axioms ShortcutComm.Public.realize
#print axioms ShortcutComm.upper_shared
#print axioms ShortcutComm.PublicTapes.select_exact
#print axioms ShortcutComm.PublicTapes.compress
#print axioms ShortcutComm.lower_tapes
#print axioms ShortcutComm.Queries.update_spec
#print axioms ShortcutComm.Queries.Updates.bits
#print axioms ShortcutComm.Queries.marks_all
#print axioms ShortcutComm.Queries.ask_spec
#print axioms ShortcutComm.Queries.session_spec
#print axioms ShortcutComm.Queries.all_queries
#print axioms ShortcutComm.Overview.sub
#print axioms ShortcutComm.Overview.through
#print axioms ShortcutComm.Overview.bits
#print axioms ShortcutComm.Overview.pair
#print axioms ShortcutComm.Overview.transfer
#print axioms ShortcutComm.Overview.local_sets
#print axioms ShortcutComm.Overview.simple
#print axioms ShortcutComm.Overview.comparison
#print axioms ShortcutComm.Examples.cube
#print axioms ShortcutComm.Examples.fourth
#print axioms ShortcutComm.Examples.monotone
#print axioms ShortcutComm.Examples.target_power
#print axioms ShortcutComm.Examples.eventually_small
#print axioms ShortcutComm.Examples.powers
#print axioms ShortcutComm.SampleCost.incidence
#print axioms ShortcutComm.SampleCost.of_cover
#print axioms ShortcutComm.SampleCost.mean
#print axioms ShortcutComm.SampleCost.rate
#print axioms ShortcutComm.SampleCost.chain_route
#print axioms ShortcutComm.SampleCost.volume
#print axioms ShortcutComm.SampleCost.rounded
#print axioms ShortcutComm.SampleCost.incoming
#print axioms ShortcutComm.SampleCost.search_spec
#print axioms ShortcutComm.SampleCost.reverse_spec
#print axioms ShortcutComm.SampleCost.capped_spec
#print axioms ShortcutComm.SampleCost.abort_count
#print axioms ShortcutComm.SampleCost.charges
#print axioms ShortcutComm.SampleCost.page_five
#print axioms ShortcutComm.SampleCost.joint
#print axioms ShortcutComm.SampleCost.uniform
#print axioms ShortcutComm.SampleCost.bounded_error
#print axioms ShortcutComm.SampleCost.chosen
