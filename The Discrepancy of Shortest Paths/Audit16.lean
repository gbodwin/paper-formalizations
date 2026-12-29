import Integrated
import Lean.Util.CollectAxioms

open Lean

/-- Only the single explicitly named sample binder may disappear. -/
private def eraseSample : Expr → Option Expr
  | .forallE n d b bi =>
    if d.getAppFn.isConstOf `PathDiscrepancy.Grid.Sampling ||
        d.getAppFn.isConstOf `PathDiscrepancy.Grid.Dyadic.DyadicSampling then
      if b.hasLooseBVar 0 then none else some (b.lowerLooseBVars 1 1)
    else (eraseSample b).map (fun b' => .forallE n d b' bi)
  | _ => none

run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let extra := #[`Net,`Rounding,`Spread,`Realize,`ExactGrid,`Direct,`LineTransfer,
    `RMSBoundary,`SharedTrial,`GraphBatch,`Specialized]
  let legacy := #[`PrivacyAtOne,`TreeArcs,`CandidateMetric,`CandidateScale,`CandidateGraph,
    `CandidateFamily,`CandidateResult]
  let mut n : Nat := 0
  let mut old : Nat := 0
  let mut counts : NameMap Nat := {}
  let mut comparisons : Nat := 0
  for (name,info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let some m := mods[i.toNat]? | continue
    if !extra.contains m then
      if legacy.contains m || (`PathDiscrepancy).isPrefixOf m then old := old + 1
      continue
    if info.isUnsafe then throwError "Unsafe declaration {name}"
    if let .axiomInfo _ := info then throwError "New axiom {name}"
    for ax in ← collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"
    n := n + 1
    counts := counts.insert m (counts.getD m 0 + 1)
    if m != `Specialized then continue
    let .str pre leaf := name | throwError "Malformed specialization {name}"
    unless leaf.endsWith "_grid" do throwError "Unexpected specialization {name}"
    let orig := Name.str pre (leaf.dropEnd 5).toString
    let some decl := env.find? orig | throwError "Original absent {orig}"
    unless decl.levelParams.length == info.levelParams.length do
      throwError "Universe count changed {orig}"
    let ty := decl.type.instantiateLevelParams decl.levelParams (info.levelParams.map Level.param)
    let some desired := eraseSample ty | throwError "Missing or dependent sample binder {orig}"
    unless desired == info.type do throwError "Different type {orig}\n{desired}\n{info.type}"
    let refs := info.getUsedConstantsAsSet
    let required := if orig == `PathDiscrepancy.Grid.Dyadic.six_ten then
      `PathDiscrepancy.Grid.Dyadic.Net.dyadic else `PathDiscrepancy.Grid.Dyadic.Net.sampling
    unless refs.contains orig && refs.contains required do throwError "Unexpected proof {name}"
    comparisons := comparisons + 1
    logInfo m!"Type matched {name}"
  unless old == 2934 && comparisons == 17 do throwError "Incomplete check {old} {comparisons}"
  for m in extra do
    unless counts.contains m do throwError "Missing {m}"
    logInfo m!"Module {m} has {counts.getD m 0} declarations."
  logInfo m!"Audited {n} new and located {old} frozen declarations. {comparisons} type matches."
  let targets := #[
    (`PathDiscrepancy.Grid.Dyadic.Net.paper, #[`PathDiscrepancy.Grid.Dyadic.six_ten,
      `PathDiscrepancy.Grid.Dyadic.induce,`PathDiscrepancy.Grid.Dyadic.Net.sample,
      `PathDiscrepancy.Grid.Dyadic.Net.overlap,`PathDiscrepancy.Grid.Dyadic.Net.nearest,
      `PathDiscrepancy.Grid.Dyadic.Net.hit,`PathDiscrepancy.Grid.compressed_unique]),
    (`PathDiscrepancy.Grid.Dyadic.Net.exact_induced, #[`PathDiscrepancy.Grid.Dyadic.Net.sample,
      `PathDiscrepancy.Grid.Dyadic.select_rows,`PathDiscrepancy.Grid.Dyadic.induce]),
    (`PathDiscrepancy.Search.Word.shared_runtime, #[`PathDiscrepancy.Search.Word.list_runtime,
      `PathDiscrepancy.Work.Shared.batch_exact]),
    (`PathDiscrepancy.LineTransfer.directed_bound, #[`PathDiscrepancy.LineTransfer.oriented]),
    (`PathDiscrepancy.LineTransfer.undirected_bound, #[`PathDiscrepancy.LineTransfer.unoriented]),
    (`PathDiscrepancy.RMS.Boundary.simple_paths, #[`PathDiscrepancy.RMS.Boundary.average])]
  for (root,needs) in targets do
    let mut seen : NameSet := {}
    let mut queue := #[root]
    let mut cursor : Nat := 0
    while cursor < queue.size do
      let x := queue[cursor]!
      cursor := cursor + 1
      if seen.contains x then continue
      seen := seen.insert x
      let some c := env.find? x | throwError "Missing {x}"
      for r in c.getUsedConstantsAsSet do
        if seen.contains r then continue
        let some i := env.getModuleIdxFor? r | continue
        let some m := mods[i.toNat]? | continue
        unless extra.contains m || legacy.contains m || (`PathDiscrepancy).isPrefixOf m do continue
        if legacy.contains m || m == `PathDiscrepancy.HistoricalTrace ||
            (`PathDiscrepancy.Diagnostics).isPrefixOf r then throwError "Unexpected {r} in {root}"
        queue := queue.push r
    for need in needs do
      unless seen.contains need do throwError "No dependency on {need} in {root}"
    logInfo m!"Checked closure {root}"

#print PathDiscrepancy.Grid.Dyadic.Sample
#print PathDiscrepancy.Grid.Dyadic.Induced
#check PathDiscrepancy.Grid.Dyadic.Net.sample
#check PathDiscrepancy.Grid.Dyadic.Net.every
#check PathDiscrepancy.Grid.Dyadic.Net.exact_induced
#check PathDiscrepancy.Grid.Dyadic.Net.paper
#check PathDiscrepancy.Grid.Dyadic.six_ten_grid
#check PathDiscrepancy.Grid.planar_all_pairs_grid
#check PathDiscrepancy.Grid.privacy_at_one_grid
#check PathDiscrepancy.Search.Word.shared_runtime
#print axioms PathDiscrepancy.Grid.Dyadic.Net.paper
#print axioms PathDiscrepancy.Grid.Dyadic.Net.exact_induced
#print axioms PathDiscrepancy.Grid.Dyadic.six_ten_grid
#print axioms PathDiscrepancy.Search.Word.shared_runtime
