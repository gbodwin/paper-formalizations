import PublicGoods
import Lean.Util.CollectAxioms
set_option autoImplicit false
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut modules : Nat := 0
  let mut declarations : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.toList do
    let some j := env.getModuleIdxFor? n | continue
    let some moduleName := moduleNames[j.toNat]? | continue
    if (`PublicGoods).isPrefixOf moduleName then declarations := declarations.push (n, ci)
  for mod in moduleNames do
    if !(`PublicGoods).isPrefixOf mod then continue
    modules := modules + 1
    let mut count : Nat := 0
    let mut thms : Nat := 0
    let mut deps : NameSet := {}
    for (name, ci) in declarations do
      let some idx := env.getModuleIdxFor? name | continue
      if moduleNames[idx.toNat]? != some mod then continue
      if ci.isUnsafe || ci.isPartial then
        unless #[`PublicGoods.Economy.loop._unsafe_rec, `PublicGoods.Economy.sweep._unsafe_rec, `PublicGoods.Economy.Code.run._unsafe_rec, `PublicGoods.Economy.initSteps._unsafe_rec, `PublicGoods.Economy.Transport.traffic._unsafe_rec, `PublicGoods.Economy.Transport.Program.run._unsafe_rec, `PublicGoods.Exact.budget._unsafe_rec, `PublicGoods.Exact.solve._unsafe_rec, `PublicGoods.Exact.scan._unsafe_rec, `PublicGoods.Exact.eliminate._unsafe_rec, `PublicGoods.Exact.iterate._unsafe_rec, `PublicGoods.Exact.Bits.loopLP._unsafe_rec].contains name do
          throwError "unexpected unsafe declaration: {name}"
        logInfo m!"Compiler-generated recursion shim {name}, included in axiom traversal"
      if ci.isAxiom then throwError "project axiom {name}"
      if ci.isTheorem then thms := thms + 1
      count := count + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Forbidden axiom {ax} via {name}"
        deps := deps.insert ax
    if count == 0 && mod != `PublicGoods then throwError "no declarations in {mod}"
    total := total + count
    logInfo m!"{mod} declarations {count}, theorems {thms}, recursive axioms {deps.toList}"
  if modules != 82 then throwError "Unexpected module count: {modules}"
  logInfo m!"PASS {modules} modules including index, {total} declarations"

#print axioms PublicGoods.Economy.theorem9_weak
#print axioms PublicGoods.Economy.theorem9
#print axioms PublicGoods.Economy.theorem16
#print axioms PublicGoods.Economy.local_iff
#print axioms PublicGoods.Economy.theorem17
#print axioms PublicGoods.Economy.tester
#print axioms PublicGoods.Economy.approximate
#print axioms PublicGoods.Economy.lemma12
#print axioms PublicGoods.Economy.lemma13
#print axioms PublicGoods.Counterexamples.theorem9_counterexample
#print axioms PublicGoods.Counterexamples.lemma20_normalized_failure
#print axioms PublicGoods.Economy.capped_local_iff
#print axioms PublicGoods.Economy.budget_local_iff
#print axioms PublicGoods.Economy.budget_certificate
#print axioms PublicGoods.Economy.radial_positive_certified
#print axioms PublicGoods.Economy.theorem17_finite
#print axioms PublicGoods.Economy.finiteSolver
#print axioms PublicGoods.Counterexamples.three_certified
#print axioms PublicGoods.Counterexamples.three_no_budget
#print axioms PublicGoods.Counterexamples.edge_result
#print axioms PublicGoods.Counterexamples.bad_program4
#print axioms PublicGoods.Counterexamples.unsafe_first_hit
#print axioms PublicGoods.ValueBarrier.no_value_decider
#print axioms PublicGoods.Economy.pack_progress
#print axioms PublicGoods.Economy.Transport.batch_bound
#print axioms PublicGoods.Economy.Transport.exact_payload
#print axioms PublicGoods.Economy.Transport.exactBackend
#print axioms PublicGoods.Counterexamples.Trap.slope_limit
#print axioms PublicGoods.Counterexamples.Trap.unique
#print axioms PublicGoods.Counterexamples.Trap.both_rules
#print axioms PublicGoods.Counterexamples.Trap.indispensable
#print axioms PublicGoods.Counterexamples.Trap.correct_hit
#print axioms PublicGoods.Exact.solution
#print axioms PublicGoods.Exact.valid_iff
#print axioms PublicGoods.Exact.check_sound
#print axioms PublicGoods.Exact.classify_iff
#print axioms PublicGoods.Exact.classify_some
#print axioms PublicGoods.Exact.classify_bound
#print axioms PublicGoods.Exact.projected_gain
#print axioms PublicGoods.Exact.stage_volume
#print axioms PublicGoods.Exact.bottom_spec
#print axioms PublicGoods.Exact.residual_iff
#print axioms PublicGoods.Exact.packQ_spec
#print axioms PublicGoods.Exact.pricesQ_checked
#print axioms PublicGoods.Exact.priceCheck_sound
#print axioms PublicGoods.Exact.batchQ_spec
#print axioms PublicGoods.Exact.validatedBatch_spec
#print axioms PublicGoods.Exact.Bits.basic_width
#print axioms PublicGoods.Exact.Bits.shortCheck_sound
#print axioms PublicGoods.Exact.Bits.Work.measured_check
#print axioms PublicGoods.Exact.Bits.Work.work_bound
#print axioms PublicGoods.Exact.Bits.price_reply
#print axioms PublicGoods.Exact.Bits.pack_reply
#print axioms PublicGoods.Exact.Bits.reduction
#print axioms PublicGoods.Exact.Bits.validate_iff
#print axioms PublicGoods.Exact.Bits.complete_spec
#print axioms PublicGoods.Exact.Bits.accepted
