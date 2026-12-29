import Completion
import FiniteMax
import Spectral
import Fidelity
import Notes
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`Notes,`Fidelity,`FiniteMax,`Spectral,`Completion] do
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

#print axioms Notes.theorem1
#print axioms Notes.theorem2
#print axioms Notes.theorem3
#print axioms Notes.theorem4
#print axioms Notes.theorem5
#print axioms Notes.theorem6
#print axioms Notes.theorem7
#print axioms Notes.theorem9
#print axioms Notes.theorem10
#print axioms Notes.theorem11
#print axioms Notes.theorem12
#print axioms Notes.lemma8
#print axioms Notes.ContinuousCase.theorem13
#print axioms Notes.ContinuousCase.graphon_extrema
#print axioms FiniteMax.cut_max
#print axioms FiniteMax.rank_max
#print axioms Spectral.theorem1
#print axioms Spectral.theorem2
#print axioms Spectral.theorem3
#print axioms Fidelity.cost_iff
#print axioms Fidelity.graph_estimator
#print axioms Fidelity.top_cut_as_tests
#print axioms Completion.theorem13
