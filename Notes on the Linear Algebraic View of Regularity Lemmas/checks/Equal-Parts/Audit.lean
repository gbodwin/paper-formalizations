import EqualDemo
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`Notes.Core,`Notes.Matrix,`Notes.Partition,`Notes.Discrepancy,`Notes.Regularity,`Notes.Equal,`Projection,`Search,`Driver,`Witness,`Cells,`Blocks,`Assembly,`Rows,`Parent,`TheoremEleven,`Compact,`Charges,`EqualDemo] do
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

#print axioms Balanced.local_spec
#print axioms Balanced.tail_card
#print axioms Balanced.spare_eq
#print axioms Balanced.Exact.complete
#print axioms Balanced.ordered_spec
#print axioms Balanced.exact_cut
#print axioms Balanced.parent_valid
#print axioms Balanced.graph_certificate
#print axioms Balanced.graph11_spec
#print axioms Balanced.compact_eq
#print axioms Balanced.compact_bounds
