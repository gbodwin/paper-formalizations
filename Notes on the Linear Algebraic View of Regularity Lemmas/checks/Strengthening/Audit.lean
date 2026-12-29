import OptimalRank
import Bundle
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`Notes.Core,`Notes.Matrix,`Notes.Partition,`Notes.Discrepancy,`Notes.Regularity,`Spectral,`FiniteMax,`Frame,`Variational,`Truncate,`OptimalRank,`Directions,`Rectangles,`Density,`Matching,`Conventions] do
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

#print axioms Paths.projection
#print axioms Paths.printed
#print axioms Paths.length
#print axioms Paths.terminal
#print axioms Sharp.identity
#print axioms Sharp.full
#print axioms Sharp.spectral_one
#print axioms Sharp.one_to_k
#print axioms Sharp.captured
#print axioms Sharp.truncate
#print axioms Sharp.average
#print axioms Sharp.printed_example
#print axioms Sharp.upper
#print axioms Sharp.lower
#print axioms Sharp.universal_iff
#print axioms CutReview.rank_bound
#print axioms CutReview.classical_bound
#print axioms CutReview.greatest
#print axioms Density.printed
#print axioms Density.sandwich
#print axioms Density.to_large
#print axioms Density.from_large
#print axioms Density.fixed_partition
#print axioms Conventions.overlap
#print axioms Conventions.partition
#print axioms Conventions.edge
#print axioms Conventions.one_edge
#print axioms SparseNotes.general_bound
#print axioms SparseNotes.edges
#print axioms SparseNotes.obstruction
#print axioms SparseNotes.no_uniform_bound
