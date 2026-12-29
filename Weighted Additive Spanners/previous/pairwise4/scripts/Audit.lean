import SpannerExec
import WeightedAdditive
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`WeightedAdditive, `SpannerExec] do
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

#print axioms WA.theorem1
#print axioms WA.theorem2
#print axioms WA.theorem3
#print axioms WA.theorem4
#print axioms WA.theorem5
#print axioms WA.theorem6
#print axioms WA.theorem7
#print axioms WA.theorem8
#print axioms WA.theorem9
#print axioms WA.theorem10
#print axioms WA.theorem11
#print axioms WA.theorem12
#print axioms Independent.scope
#print axioms WA.lemma1
#print axioms WA.lemma2
#print axioms WA.lemma3
#print axioms WA.lemma4
#print axioms WA.random7
#print axioms WA.random8
#print axioms WA.random9
#print axioms WA.random10
#print axioms WA.random11
#print axioms WA.random12
#print axioms WA.bernoulli7
#print axioms WA.bernoulli8
#print axioms WA.bernoulli9
#print axioms WA.bernoulli10
#print axioms WA.bernoulli11
#print axioms WA.bernoulli12
#print axioms WA.amplified11
#print axioms WA.whp11
#print axioms WA.cliqueObstruction
#print axioms WA.invalid8
#print axioms WA.majority5
#print axioms WA.uncapped11
#print axioms WA.direct7
#print axioms WA.lemma5
#print axioms WA.Path.exactCost
#print axioms WA.NearExample.nearFailure
#print axioms WA.TailExample.tailFailure
#print axioms WA.LongExample.longFailure
#print axioms WA.History.bounds
#print axioms WA.History.terminal
#print axioms WA.History.budget
#print axioms WA.Exec.Network.checked_iff
#print axioms WA.Exec.exactDistance
#print axioms WA.Exec.unreachable
#print axioms WA.Exec.original
#print axioms WA.Exec.initial_spec
#print axioms WA.Exec.skip_iff
#print axioms WA.Exec.decision
#print axioms WA.Exec.scan_spec
#print axioms WA.Exec.Legal.history
#print axioms WA.Exec.query_count
#print axioms WA.Exec.solve_spec
#print axioms WA.Exec.subset6
#print axioms WA.Exec.returned_distance
#print axioms WA.Exec.run_spec
#print axioms WA.Exec.reject_iff
#print axioms WA.Exec.readback
#print axioms WA.Exec.readback_computed
#print axioms main
