import Restoration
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
        if (`Restoration).isPrefixOf mod then
          count := count + 1
          seen := seen.insert mod
          for ax in ← Lean.collectAxioms name do
            unless allowed.contains ax do
              throwError "Dependency {ax} in {name} from {mod} is outside the permitted set"
  if count == 0 then throwError "No paper declarations were audited"
  for mod in seen.toList do
    logInfo m!"Checked declarations from {mod}"
  logInfo m!"Recursive axiom check passed for {count} declarations in {seen.size} modules"

#print axioms Restoration.remark11
#print axioms Restoration.corollary3
#print axioms Restoration.Walk.first
#print axioms Restoration.Walk.split
#print axioms Restoration.hall_iff
#print axioms Restoration.lemma20
#print axioms Restoration.min_saturates
#print axioms Restoration.lemma25
#print axioms Restoration.distances_exist
#print axioms Restoration.lemma24
#print axioms Restoration.lemma24_exists
#print axioms Restoration.lemma24_cost
#print axioms Restoration.Rows.lemma21
#print axioms Restoration.Rows.corollary22
#print axioms Restoration.Rows.lemma23
#print axioms Restoration.Rows.separation
#print axioms Restoration.Rows.charge_lower
#print axioms Restoration.Rows.certified_count
#print axioms Restoration.Rows.rejected_count
#print axioms Restoration.Rows.faultReduce_count
#print axioms Restoration.Greedy.exact_exists
#print axioms Restoration.Greedy.partition
#print axioms Restoration.Greedy.alternating
#print axioms Restoration.Greedy.exact_charge
#print axioms Restoration.Greedy.charge_cap
#print axioms Restoration.Alternating.metric
#print axioms Restoration.Exception.exceptional_edge
#print axioms Restoration.Path.valid_result
#print axioms Restoration.Path.empty_pass
#print axioms Restoration.Path.unit_pass
#print axioms Restoration.Path.accepted
#print axioms Restoration.Path.positive_simple
#print axioms Restoration.Path.Simple.size
#print axioms Restoration.theorem4_upper
#print axioms Restoration.theorem4_lower
#print axioms Restoration.theorem6
#print axioms Restoration.theorem7
#print axioms Restoration.theorem8
#print axioms Restoration.theorem26
#print axioms Restoration.Rows.adjacencies
#print axioms Restoration.strict_count
#print axioms Restoration.Greedy.size_bound
#print axioms Restoration.Search.bracket
#print axioms Restoration.Search.endpoint_spec
#print axioms Restoration.Search.run_spec
#print axioms Restoration.Search.measured_spec
#print axioms Restoration.Search.trace_spec
#print axioms Restoration.Search.total_charge
#print axioms Restoration.Search.runtime
#print axioms Restoration.Net.simple
#print axioms Restoration.Net.valid
#print axioms Restoration.Net.lane_exists
#print axioms Restoration.Net.protected_walk
#print axioms Restoration.Gadget.left_one
#print axioms Restoration.Gadget.right_one
#print axioms Restoration.Gadget.left_two
#print axioms Restoration.Gadget.right_two
#print axioms Restoration.Gadget.half_bound
#print axioms Restoration.Gadget.lemma14
#print axioms Restoration.Gadget.no_partition
#print axioms Restoration.Gadget.input
#print axioms Restoration.Gadget.proposition12
#print axioms Restoration.Gadget.proposition13
#print axioms Restoration.Gadget.corollary15
#print axioms Restoration.Gadget.lemma14_any
#print axioms Restoration.Relax.sweep_spec
#print axioms Restoration.Relax.run_spec
#print axioms Restoration.Relax.cover
#print axioms Restoration.Relax.query_work
#print axioms Restoration.Work.update_eq
#print axioms Restoration.Work.loop_spec
#print axioms Restoration.Work.ask_spec
#print axioms Restoration.Work.entry_spec
#print axioms Restoration.Work.test25
#print axioms Restoration.Work.tables_eq
#print axioms Restoration.Work.reduce_spec
#print axioms Restoration.Work.reduction24
#print axioms Restoration.Work.trace_cost
#print axioms Restoration.Work.end_to_end
#print axioms Restoration.Work.edges
#print axioms Restoration.Work.vertices_faults
#print axioms Restoration.Ordered.Exact.choose
#print axioms Restoration.Ordered.Exact.join
#print axioms Restoration.Ordered.via_spec
#print axioms Restoration.Ordered.via_work
#print axioms Restoration.Ordered.uses_iff
#print axioms Restoration.Ordered.same_case
#print axioms Restoration.Ordered.orders
#print axioms Restoration.Ordered.threshold
#print axioms Restoration.Ordered.free_spec
#print axioms Restoration.Ordered.through
#print axioms Restoration.Ordered.exact_minimum
#print axioms Restoration.Ordered.unreachable
#print axioms Restoration.Ordered.criterion
#print axioms Restoration.Ordered.formula_work
#print axioms Restoration.Ordered.lemma25_general
#print axioms Restoration.Ordered.active_entry
#print axioms Restoration.Ordered.active_row
#print axioms Restoration.Ordered.overview
#print axioms Restoration.Ordered.allRows_eq
#print axioms Restoration.Ordered.algorithm1
#print axioms Restoration.Ordered.certificates
#print axioms Restoration.Reading.realize
#print axioms Restoration.Reading.Route.walk
#print axioms Restoration.Reading.scan_append
#print axioms Restoration.Reading.split_scan
#print axioms Restoration.Reading.scan_iff
#print axioms Restoration.Reading.scan_minimum
#print axioms Restoration.Reading.output_witness
