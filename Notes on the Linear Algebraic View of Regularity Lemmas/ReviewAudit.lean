import ReviewRoot
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let allNames := env.allImportedModuleNames
  let target : Array Name := #[`Arithmetic, `Assembly, `Averages, `Blocks, `Bundle, `Cells, `Charges, `Compact, `Completion, `Conventions, `Dense, `Density, `Diagonals, `Directions, `Dispatch, `Driver, `Endpoints, `Estimator, `Fidelity, `FiniteMax, `Frame, `Height, `Matching, `Notes, `Notes.Attainment, `Notes.Core, `Notes.Discrepancy, `Notes.Equal, `Notes.Extrema, `Notes.Graphon, `Notes.Limit, `Notes.Matrix, `Notes.Measurable, `Notes.Orthogonal, `Notes.Partition, `Notes.Profiles, `Notes.Regularity, `Notes.Selection, `Objective, `Operator, `Optimal, `OptimalRank, `Parent, `Projection, `Rectangles, `Rows, `Search, `SearchBits, `Selector, `SharedDen, `Spectral, `TheoremEleven, `Truncate, `Variational, `Witness]
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total : Nat := 0
  for m in target do
    unless allNames.contains m do throwError "Missing module {m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if let some m := allNames[i.toNat]? then
        if target.contains m then
          for ax in ← Lean.collectAxioms n do
            unless permitted.contains ax do throwError "Unapproved axiom {ax} for {n} from {m}"
          total := total + 1
          counts := counts.insert m (counts.getD m 0 + 1)
  for m in target do
    let c := counts.getD m 0
    if c == 0 && m != `Notes && m != `Bundle then throwError "No declaration for {m}"
    logInfo m!"{m} {c}"
  logInfo m!"Checked {total} declarations by exact defining module in {target.size} modules, permitting only {permitted}."
