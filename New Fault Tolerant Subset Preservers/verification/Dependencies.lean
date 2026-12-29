import SubsetFT
import Lean
open Lean
namespace DependencyAudit

def visit (env : Environment) (start : Name) : NameSet := Id.run do
  let mut todo := [start]
  let mut seen : NameSet := {}
  for _ in [:100000] do
    match todo with
    | [] => break
    | x :: xs =>
      todo := xs
      if seen.contains x then continue
      let some idx := env.getModuleIdxFor? x | continue
      let some mod := env.allImportedModuleNames[idx.toNat]? | continue
      unless (`SubsetFT).isPrefixOf mod do continue
      seen := seen.insert x
      let some info := env.find? x | continue
      todo := info.type.getUsedConstants.toList ++ todo
      if let some v := info.value? true then
        todo := v.getUsedConstants.toList ++ todo
  if todo.isEmpty then return seen
  return {}

run_cmd do
  let env ← getEnv
  let check := fun (start : Name) (yes no : List Name) => do
    let seen := visit env start
    for x in yes ++ no do
      unless (env.find? x).isSome do throwError "Unknown {x}"
    for x in yes do
      unless seen.contains x do throwError "{start} missing dependency {x}"
    for x in no do
      if seen.contains x then throwError "{start} depends on {x}"
    logInfo m!"Dependency check PASS {start}"
  check `SubsetFT.Draw.paper14
    [`SubsetFT.Draw.assemble15, `SubsetFT.Draw.random16, `SubsetFT.Draw.Lottery.twoHits,
     `SubsetFT.Select.exhaustive21, `SubsetFT.Select.leftoverEdges]
    [`SubsetFT.Windows.theorem14, `SubsetFT.Select.lemma15, `SubsetFT.Select.unionBound,
     `SubsetFT.Select.selected14, `SubsetFT.Reduction.claim16]
  check `SubsetFT.Path.Plan.sampled29
    [`SubsetFT.Draw.selected, `SubsetFT.Draw.bill, `SubsetFT.Draw.half, `SubsetFT.Draw.unitLong,
     `SubsetFT.Draw.bank, `SubsetFT.Path.Plan.reentry]
    [`SubsetFT.Path.longInside, `SubsetFT.Path.Plan.bank, `SubsetFT.Path.Plan.proposition29]
  check `SubsetFT.Draw.corrected
    [`SubsetFT.Draw.charge, `SubsetFT.Draw.selected, `SubsetFT.Draw.half, `SubsetFT.Path.Plan.reentry]
    [`SubsetFT.Path.longInside, `SubsetFT.Path.Plan.bank, `SubsetFT.Path.Plan.proposition29]
  check `SubsetFT.Uniform.signedSample
    [`SubsetFT.Uniform.random33, `SubsetFT.Uniform.simultaneous, `SubsetFT.Uniform.decay,
     `SubsetFT.Unlabelled.shared, `SubsetFT.Unlabelled.removeTax]
    [`SubsetFT.Unlabelled.theorem33, `SubsetFT.choose_split, `SubsetFT.landmarks]
  check `SubsetFT.Uniform.selectedRectangle
    [`SubsetFT.Uniform.randomRectangle, `SubsetFT.Uniform.someGood, `SubsetFT.Uniform.simultaneous,
     `SubsetFT.Uniform.decay, `SubsetFT.Uniform.includeUnion, `SubsetFT.Uniform.projected,
     `SubsetFT.Uniform.farRoute, `SubsetFT.Uniform.storeEnds, `SubsetFT.Select.force]
    [`SubsetFT.Unlabelled.rect_bound, `SubsetFT.Rect.rect_bound, `SubsetFT.Rect.rectangle]
  check `SubsetFT.Overlap.notDisjoint
    [`SubsetFT.Overlap.overlap, `SubsetFT.Overlap.after, `SubsetFT.Overlap.ancestors,
     `SubsetFT.Overlap.tight, `SubsetFT.Select.theorem11] []
  check `SubsetFT.Suffix.paper23and34
    [`SubsetFT.Suffix.orientedSample, `SubsetFT.Suffix.flipUsed, `SubsetFT.Suffix.absorb,
     `SubsetFT.Suffix.lastMark, `SubsetFT.Suffix.farIntact, `SubsetFT.Suffix.suffixCount,
     `SubsetFT.Suffix.coreCount, `SubsetFT.Uniform.simultaneous]
    [`SubsetFT.Uniform.selectedRectangle, `SubsetFT.Uniform.randomRectangle, `SubsetFT.Uniform.rectangle,
     `SubsetFT.Uniform.storeEnds, `SubsetFT.Rect.rectangle]
  check `SubsetFT.Suffix.orientationGap [`SubsetFT.Suffix.quadratic, `SubsetFT.Suffix.large, `SubsetFT.Suffix.imbalance] []
  check `SubsetFT.Costs.weighted25
    [`SubsetFT.Costs.estimates, `SubsetFT.Costs.optimize, `SubsetFT.Costs.cauchy,
     `SubsetFT.Costs.volume, `SubsetFT.Costs.bandCase, `SubsetFT.Costs.twoCases,
     `SubsetFT.Costs.individual, `SubsetFT.Costs.oneCut, `SubsetFT.Path.share, `SubsetFT.Path.Plan.shorten]
    [`SubsetFT.Path.Plan.proposition25, `SubsetFT.Path.Plan.block, `SubsetFT.Path.regional]
  check `SubsetFT.Costs.paper28
    [`SubsetFT.Costs.recorded, `SubsetFT.Costs.estimates, `SubsetFT.Costs.optimize,
     `SubsetFT.Select.force, `SubsetFT.Costs.Boundary, `SubsetFT.Costs.twoCases]
    [`SubsetFT.Path.lemma28, `SubsetFT.Select.lemma28, `SubsetFT.Select.ends, `SubsetFT.Path.Plan.block]
  check `SubsetFT.Costs.instantiate
    [`SubsetFT.Costs.tags, `SubsetFT.Costs.sameTree, `SubsetFT.Costs.initialSize,
     `SubsetFT.Costs.buildTable, `SubsetFT.Costs.record, `SubsetFT.Select.lemma24] []
  check `SubsetFT.Costs.printed
    [`SubsetFT.Costs.order,`SubsetFT.Costs.boundary,`SubsetFT.Costs.lowest,
     `SubsetFT.Costs.suffixCount,`SubsetFT.Costs.combine,`SubsetFT.Costs.exactGroups,`SubsetFT.Costs.sortedCase]
    [`SubsetFT.Path.Plan.block, `SubsetFT.Costs.bandCase]
  check `SubsetFT.Outgoing.outgoingFails
    [`SubsetFT.Outgoing.successBound,`SubsetFT.Outgoing.unlikely,`SubsetFT.Outgoing.failCount,
     `SubsetFT.Outgoing.loss,`SubsetFT.Outgoing.obstruction,`SubsetFT.Outgoing.required,
     `SubsetFT.Outgoing.crossing,`SubsetFT.Outgoing.absent,`SubsetFT.Outgoing.budget,
     `SubsetFT.Outgoing.two,`SubsetFT.Outgoing.acyclic,`SubsetFT.Uniform.mark]
    [`SubsetFT.Cutoff.cutoff_fails,`SubsetFT.Uniform.random33,`SubsetFT.Unlabelled.theorem33]
  check `SubsetFT.Outgoing.lastConnector
    [`SubsetFT.Outgoing.splitLast,`SubsetFT.Outgoing.outsideVia,`SubsetFT.Unlabelled.suffix,
     `SubsetFT.Unlabelled.survives,`SubsetFT.split_best]
    [`SubsetFT.Unlabelled.exactConnector,`SubsetFT.Unlabelled.theorem32]
  check `SubsetFT.ArmTie.counterexample
    [`SubsetFT.ArmTie.hard,`SubsetFT.ArmTie.finiteInput,`SubsetFT.ArmTie.forced,`SubsetFT.ArmTie.baseOpt,
     `SubsetFT.ArmTie.geometry,`SubsetFT.ArmTie.allFaults,`SubsetFT.ArmTie.noExtraction,
     `SubsetFT.ArmTie.available,`SubsetFT.ArmTie.bridges,`SubsetFT.ArmTie.ten,`SubsetFT.ArmTie.eight]
    [`SubsetFT.Attach.Family.recover]
  check `SubsetFT.ArmTie.tie
    [`SubsetFT.ArmTie.ten,`SubsetFT.ArmTie.lower,`SubsetFT.ArmTie.path,`SubsetFT.ArmTie.reverseCut]
    [`SubsetFT.Attach.Family.recover]
  check `SubsetFT.LeafCore.fails
    [`SubsetFT.LeafCore.omitted,`SubsetFT.LeafCore.avoid,`SubsetFT.LeafCore.emptySuffix,
     `SubsetFT.LeafCore.barrier,`SubsetFT.LeafCore.far,`SubsetFT.LeafCore.absent,
     `SubsetFT.LeafCore.relevant,`SubsetFT.LeafCore.bypass,`SubsetFT.Draw.preserved,`SubsetFT.Suffix.H₂]
    [`SubsetFT.Suffix.orientationGap,`SubsetFT.Suffix.inclusion,`SubsetFT.Outgoing.outgoingFails]
  check `SubsetFT.LeafCore.missingTrees
    [`SubsetFT.LeafCore.parameters,`SubsetFT.LeafCore.separation,`SubsetFT.LeafCore.fails,
     `SubsetFT.LeafCore.valid,`SubsetFT.LeafCore.noBFS,`SubsetFT.LeafCore.allWindows,
     `SubsetFT.LeafCore.repaired,`SubsetFT.Suffix.inclusion,`SubsetFT.Uniform.randomRectangle,
     `SubsetFT.Uniform.logCost,`SubsetFT.Select.theorem11]
    [`SubsetFT.Suffix.orientationGap,`SubsetFT.Outgoing.outgoingFails]
  check `SubsetFT.ExactSpokes.replacement
    [`SubsetFT.ExactSpokes.candidate,`SubsetFT.ExactSpokes.canonical,`SubsetFT.ExactSpokes.prepend,
     `SubsetFT.ExactSpokes.early,`SubsetFT.ExactSpokes.blocked,`SubsetFT.ExactSpokes.rigid]
    [`SubsetFT.Comb.forced,`SubsetFT.Comb.theorem35,`SubsetFT.Comb.weight]
  check `SubsetFT.ExactSpokes.separation
    [`SubsetFT.ExactSpokes.ordinaryTree,`SubsetFT.ExactSpokes.shortestTree,`SubsetFT.ExactSpokes.parents,
     `SubsetFT.ExactSpokes.optimum,`SubsetFT.ExactSpokes.count,`SubsetFT.ExactSpokes.distinct,
     `SubsetFT.ExactSpokes.forced,`SubsetFT.ExactSpokes.replacement,`SubsetFT.ExactSpokes.forceExit]
    [`SubsetFT.Comb.forced,`SubsetFT.Comb.theorem35,`SubsetFT.Comb.weight]
  check `SubsetFT.OnPath.omittedIntact
    [`SubsetFT.OnPath.costs,`SubsetFT.OnPath.supplied,`SubsetFT.OnPath.shortcut,
     `SubsetFT.OnPath.fromShortcut,`SubsetFT.OnPath.crossEach,`SubsetFT.OnPath.exactBypass,
     `SubsetFT.OnPath.offPath,`SubsetFT.OnPath.intactFails,`SubsetFT.OnPath.restore,
     `SubsetFT.OnPath.exactUnion,`SubsetFT.Select.theorem11]
    [`SubsetFT.LeafCore.fails,`SubsetFT.Suffix.paper23and34,`SubsetFT.Draw.paper14]
  check `SubsetFT.OnPath.criterion
    [`SubsetFT.OnPath.exactUnion,`SubsetFT.Suffix.unaffected,`SubsetFT.Select.force] []
  check `SubsetFT.OnPath.size14
    [`SubsetFT.OnPath.subsets,`SubsetFT.Draw.random16,`SubsetFT.Draw.assemble15] []
  check `SubsetFT.OnPath.size23and34
    [`SubsetFT.OnPath.rectangles,`SubsetFT.Suffix.viaSuffix] []
  check `SubsetFT.Central.shortCount
    [`SubsetFT.Central.avoids,`SubsetFT.Central.collision,`SubsetFT.Central.nonzero,
     `SubsetFT.Central.cover,`SubsetFT.Suffix.divide,`SubsetFT.Suffix.unaffected,
     `SubsetFT.Select.survive,`SubsetFT.Select.nodup] [`SubsetFT.Select.multiplicity]
  check `SubsetFT.Central.charge
    [`SubsetFT.Central.unassignedIff,`SubsetFT.Select.claim22,`SubsetFT.Select.changed,
     `SubsetFT.Select.only] [`SubsetFT.Select.multiplicity]
  check `SubsetFT.Central.bareFailure
    [`SubsetFT.Central.afterTwo,`SubsetFT.Overlap.overlap,`SubsetFT.Select.theorem11,
     `SubsetFT.Overlap.ancestors,`SubsetFT.Overlap.tight] [`SubsetFT.Overlap.notDisjoint]
  check `SubsetFT.Intersection.counterexample
    [`SubsetFT.Intersection.entries,`SubsetFT.Intersection.regions,`SubsetFT.Intersection.exactGraph,
     `SubsetFT.Intersection.forced,`SubsetFT.Intersection.sharp,`SubsetFT.Intersection.oneTree,
     `SubsetFT.Intersection.witness,`SubsetFT.Overlap.ancestors,`SubsetFT.Overlap.partition,
     `SubsetFT.Select.prices,`SubsetFT.makeTree,`SubsetFT.Select.theorem11]
    [`SubsetFT.Central.bareFailure,`SubsetFT.Select.lemma19,`SubsetFT.Select.count19]
  check `SubsetFT.Intersection.sumBound
    [`SubsetFT.Select.offLCA,`SubsetFT.Select.lca_unique,`SubsetFT.Intersection.occurrence]
    [`SubsetFT.Select.lemma19,`SubsetFT.Select.count19,`SubsetFT.Select.sumAux]
  check `SubsetFT.Intersection.faithful
    [`SubsetFT.Select.count19,`SubsetFT.Select.sumAux,`SubsetFT.Intersection.occurrence]
    [`SubsetFT.Select.lemma19]
  check `SubsetFT.Intersection.compression
    [`SubsetFT.Intersection.expansion,`SubsetFT.Intersection.insideList,
     `SubsetFT.Intersection.suffix,`SubsetFT.Intersection.liftInside,
     `SubsetFT.Select.nodup,`SubsetFT.Select.entryWalk,`SubsetFT.Select.join]
    [`SubsetFT.Select.auxiliary19,`SubsetFT.Select.lemma19]
  check `SubsetFT.Validation.localCompletion
    [`SubsetFT.Validation.allCharged, `SubsetFT.Validation.repaired27, `SubsetFT.Validation.oldPrefix,
      `SubsetFT.Validation.localHead, `SubsetFT.Costs.listed, `SubsetFT.Costs.paper28,
      `SubsetFT.Costs.recorded] [`SubsetFT.Escape.lemma27_witness]
  check `SubsetFT.Validation.repaired27
    [`SubsetFT.Validation.prefixBound, `SubsetFT.Suffix.divide, `SubsetFT.Costs.listed]
    [`SubsetFT.Costs.paper28, `SubsetFT.Escape.lemma27_witness]
  check `SubsetFT.Validation.singleton
    [`SubsetFT.Validation.nonnegativeWalk, `SubsetFT.Unlabelled.reach] [`SubsetFT.singleton_empty]
  check `SubsetFT.Halving.partition
    [`SubsetFT.Halving.chain, `SubsetFT.Halving.sameTier, `SubsetFT.Halving.cross,
      `SubsetFT.Select.side_cover] [`SubsetFT.Select.lemma13]
  check `SubsetFT.Remarks.weak101
    [`SubsetFT.Remarks.trade, `SubsetFT.Transfer.Hard.theorem39, `SubsetFT.Attach.Box.square]
    [`SubsetFT.Attach.theorem9, `SubsetFT.Attach.Hyp8]
  check `SubsetFT.Remarks.necessary
    [`SubsetFT.Remarks.targetCap, `SubsetFT.makeReverse] []
  check `SubsetFT.Intro.sourcewise
    [`SubsetFT.makeTree, `SubsetFT.bundle, `SubsetFT.Preserves.drop] []
  check `SubsetFT.Layers.characterization
    [`SubsetFT.Layers.unique] [`SubsetFT.Layers.obstruction, `SubsetFT.Layers.shifted]
  check `SubsetFT.Transfer.Hard.passes
    [`SubsetFT.Transfer.Hard.run, `SubsetFT.Transfer.Hard.markedStep,
     `SubsetFT.Transfer.Hard.path, `SubsetFT.Transfer.Hard.identify]
    [`SubsetFT.Transfer.Hard.recover, `SubsetFT.Transfer.Hard.transfer]
end DependencyAudit
