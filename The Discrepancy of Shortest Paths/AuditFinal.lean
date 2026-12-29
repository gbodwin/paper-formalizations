import DiscrepancyFinal
import Lean.Util.CollectAxioms
open Lean

run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let new := #[`HalfMass,`TreeMass,`EveryTree,`TraceExact,`SharpDirected,`TableBounds,`DiscrepancyFinal]
  let extra := #[`Net,`Rounding,`Spread,`Realize,`ExactGrid,`Direct,`LineTransfer,
    `RMSBoundary,`SharedTrial,`GraphBatch,`Specialized,`Integrated,`SampledRate,
    `PrivacyAtOne,`TreeArcs,`CandidateMetric,`CandidateScale,`CandidateGraph,
    `CandidateFamily,`CandidateResult]
  if mods.contains `RawDiagnostic then throwError "Diagnostic in proof closure"
  let mut old : Nat := 0
  let mut counts : NameMap Nat := {}
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let some m := mods[i.toNat]? | continue
    unless new.contains m || extra.contains m || (`PathDiscrepancy).isPrefixOf m do continue
    if info.isUnsafe then throwError "Unsafe {name}"
    if let .axiomInfo _ := info then throwError "New axiom {name}"
    for ax in ← collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"
    if new.contains m then
      counts := counts.insert m (counts.getD m 0 + 1)
      n := n+1
    else old := old+1
  unless old == 3130 do throwError "Frozen declaration count {old}"
  for m in new do
    let k := counts.getD m 0
    if k == 0 then throwError "Missing {m}"
    logInfo m!"{m} contains {k} declarations"
  for (name, needed) in #[
    (`PathDiscrepancy.SharpDirected.family, #[`PathDiscrepancy.SharpDirected.transfer, `PathDiscrepancy.Grid.raw_family_grid, `PathDiscrepancy.LarsenTrace]),
    (`PathDiscrepancy.SharpDirected.transfer, #[`PathDiscrepancy.SharpDirected.add, `PathDiscrepancy.Shortcuts.System.rev, `PathDiscrepancy.Directed.shortest_arcs]),
    (`PathDiscrepancy.RMS.Rectangular.display, #[`PathDiscrepancy.RMS.spectrum, `PathDiscrepancy.RMS.select_rank, `PathDiscrepancy.RMS.Rectangular.Lemma81]),
    (`PathDiscrepancy.HalfMass.family, #[`PathDiscrepancy.HalfMass.balanced, `PathDiscrepancy.HalfMass.rootLink]),
    (`PathDiscrepancy.HalfMass.all_pairs, #[`PathDiscrepancy.HalfMass.every]),
    (`PathDiscrepancy.Entropy.book_restricted, #[`PathDiscrepancy.Entropy.fourth, `PathDiscrepancy.Entropy.from_book]),
    (`PathDiscrepancy.Entropy.sparse, #[`PathDiscrepancy.directed_one_six, `PathDiscrepancy.RMS.upper_fourth])] do
    let some info := env.find? name | throwError "Missing {name}"
    for dep in needed do
      unless info.getUsedConstantsAsSet.contains dep do throwError "{name} missing {dep}"
    logInfo m!"Verified dependencies {name}"
  logInfo m!"Audited {old} frozen and {n} supplement declarations, total {old+n}."
#check PathDiscrepancy.SharpDirected.family
#check PathDiscrepancy.SharpDirected.transfer
#check PathDiscrepancy.RMS.Rectangular.display
#check PathDiscrepancy.HalfMass.family
#check PathDiscrepancy.HalfMass.all_pairs
#check PathDiscrepancy.Entropy.book_restricted
#check PathDiscrepancy.Entropy.sparse
