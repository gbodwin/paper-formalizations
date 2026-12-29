import LongPath
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let project : Array Name := #[`Better.Paths, `Better.Labels, `Better.Cluster, `Better.Dense, `Better.Combine, `Better.Upper, `Better.Cover, `Better.Bottleneck, `Better.Reroute, `Better.Excursion, `Better.Correctness, `Better.Segments, `Better.Tree, `Better.Local, `Better.Initialize, `Better.Tracks, `Better.Volume, `Better.Sides, `Better.Prices, `Better.Gain, `Better.Completion, `Better.Replace, `Better.Rates, `Better.SmallDemand, `Better.FirstLast, `Better.Forest, `Better.Internal, `Better.SpannerTheorems, `Better.RealSpanners, `Better.Schemes, `Better.Layers, `Better.Overlay, `Better.Fields, `Better.Parameters, `Better.Lower, `Better.RealBounds, `Spanner, `Better.Native, `Better.Extension, `Better.Tradeoff, `Better.Exponents, `Better.Single, `Better.Delete, `Better.Runtime, `Better.Matrix, `Better.Scan, `Better.Trial, `Better.Program, `Better.ExactReads, `Better.Hub, `Better.Corner, `Better.Middle, `Better.PricesMiddle, `Better.Shortcut, `Better.Intervals, `Better.Hybrid, `Better.Admissible, `Better.History, `Better.Terminal, `Better.Packing, `Better.Portal, `Better.Deficit, `Better.Prepared, `Better.Design, `Better.DesignedRate, `Better.Exclusions, `Better.Prefix, `Better.RimRun, `Better.RimCost, `Better.RimDesign, `Better.RimRate, `Better.CoverLimit, `Better.Strip, `Better.StripSize, `Better.StripGate, `Better.StripBarrier, `Better.StripScale, `Better.Separation, `Better.Spine, `Better.Quiet, `Better.Rectangle, `Better.Tie, `Better.Arrivals, `Better.Purchases, `Better.ContactBound, `Better.ContactRate, `Better, `InitScale, `InitInner, `InitGuard, `InitLocal, `InitCover, `InitRate, `TouchScale, `TouchInner, `TouchGain, `TouchCount, `TouchBudget, `TouchCover, `TouchRate, `WideGuard, `WideExponents, `WideInner, `WideCover, `WideRate, `Coefficient, `Neighborhood, `ClusterDiameter, `PrintedInit, `PrintedEnds, `PrintedGain, `Unbalanced, `Payment, `PrintedRun, `PrintedScale, `Perturbation, `UniqueRoutes, `ConsistentRoutes, `BatchObstruction, `BatchRepair, `SchemeIff, `LinePartition, `Trim, `Rectangle, `Necessary, `General, `Denominator, `Branch, `Orientation, `Hyperplanes, `RandomWeight, `RandomOptimal, `RandomRule, `ProductLaw, `Inside, `Rooted, `SourceExtension, `RealGrowth, `RealCover, `RealScales, `RealEnds, `EventCounts, `RealSweep, `Balanced, `Continuum, `Potential, `Selection, `ExactRadii, `DenseLocal, `SharpInner, `Allocations, `LiteralInit, `LiteralScales, `ReserveCost, `BalancedConflict, `LiteralSweep, `Eligible, `LiteralBalance, `Literal, `ForkGraph, `ForkPaths, `ArcSupport, `ForkEvents, `InSupport, `EventBound, `Retie, `ForcedArcs, `ForkSeparation, `Branching, `LocalDelete, `Tracks, `Neighbors, `Hits, `LocalSize, `SplitRun, `Rounds, `CostRun, `GreedyRate, `MatrixRuns, `Greedy, `LongPath]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  for (name, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let some m := env.allImportedModuleNames[i.toNat]? | continue
    unless project.contains m do continue
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial {name}"
    for a in ← Lean.collectAxioms name do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {name}"
    count := count + 1
    seen := seen.insert m
  unless project.size == 181 && project.all env.allImportedModuleNames.contains && count == 2533 do
    throwError "Unexpected audit scope {count}"
  logInfo m!"Checked {project.size} imported modules and {count} declarations across {seen.toList.length} nonempty modules"

#print axioms Better.theorem_six
#print axioms Better.Greedy.size
#print axioms Better.Greedy.ten
#print axioms Better.Greedy.matrix
#print axioms Better.LongPath.sharp
#print axioms Better.Balls.balanced_literal
#print axioms Better.Balls.unit_error
#print axioms Better.Balls.single_positive
