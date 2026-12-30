import HierarchyRC
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project : Array Name := #[`Accuracy211,`Exact35,`Joint35,`Scales53,`Monotone515,`Accuracy36,`Balance13,`Balanced31,`Base513,`Basin,`Both,`Bounds13,`Build13,`Cap,`CapBuy,`CapLong,`CapProfile,`Chain515,`Charge31,`Coins,`Common36,`Cost31,`Endpoints35,`Envelope36,`Failure,`First36,`Full31,`Geometric36,`Hierarchy,`Hierarchy.Asymmetric,`Hierarchy.Basic,`Hierarchy.Bernoulli,`Hierarchy.Box,`Hierarchy.Buying,`Hierarchy.Charge,`Hierarchy.Clock,`Hierarchy.Clusters,`Hierarchy.Construct,`Hierarchy.Core,`Hierarchy.Corrections,`Hierarchy.Counts,`Hierarchy.Directed,`Hierarchy.EmuBuild,`Hierarchy.EmuPaths,`Hierarchy.EmuRatio,`Hierarchy.Emulator,`Hierarchy.Epsilon,`Hierarchy.Expansion,`Hierarchy.Extend,`Hierarchy.Family,`Hierarchy.Fidelity,`Hierarchy.Forest,`Hierarchy.Frame,`Hierarchy.FullBudget,`Hierarchy.FullLocal,`Hierarchy.FullScale,`Hierarchy.Geometry,`Hierarchy.GirthPremise,`Hierarchy.Global,`Hierarchy.Hesse,`Hierarchy.HighBase,`Hierarchy.HighCount,`Hierarchy.HighEmulator,`Hierarchy.HighFamily,`Hierarchy.HighOracle,`Hierarchy.HighScale,`Hierarchy.HighSchedule,`Hierarchy.HighSpanner,`Hierarchy.HighTheorem,`Hierarchy.HopBase,`Hierarchy.HopBuild,`Hierarchy.HopCross,`Hierarchy.HopFamily,`Hierarchy.HopLayer,`Hierarchy.HopMetric,`Hierarchy.HopPack,`Hierarchy.HopPad,`Hierarchy.HopScore,`Hierarchy.HopStage,`Hierarchy.HopTheorem,`Hierarchy.Intervals,`Hierarchy.Line,`Hierarchy.LongDistance,`Hierarchy.LongEnds,`Hierarchy.LongRate,`Hierarchy.LongTheorem,`Hierarchy.Margin,`Hierarchy.Mixed,`Hierarchy.MixedUpper,`Hierarchy.NoSmall,`Hierarchy.Packing,`Hierarchy.Padding,`Hierarchy.Paint,`Hierarchy.Paper,`Hierarchy.Peel,`Hierarchy.PowerRatio,`Hierarchy.Product,`Hierarchy.ProductGirth,`Hierarchy.PromotionBuild,`Hierarchy.PromotionChain,`Hierarchy.PromotionCost,`Hierarchy.Prune,`Hierarchy.RandomSpanner,`Hierarchy.Recurrence,`Hierarchy.Reserve,`Hierarchy.Rising,`Hierarchy.Sampling,`Hierarchy.Scale,`Hierarchy.Schedule,`Hierarchy.SharpDistance,`Hierarchy.SharpLocal,`Hierarchy.SharpRate,`Hierarchy.SharpTheorem,`Hierarchy.Shortcut,`Hierarchy.ShortcutCounts,`Hierarchy.Size,`Hierarchy.Stage,`Hierarchy.Stretch,`Hierarchy.StrictBalls,`Hierarchy.StrictValue,`Hierarchy.Sublinear,`Hierarchy.Thin,`Hierarchy.ThinBox,`Hierarchy.Track,`Hierarchy.TwoEnds,`Hierarchy.TwoRegimes,`Hierarchy.UpperTheorem,`Hierarchy.WireGirth,`Hierarchy.Wiring,`Higher36,`Improved36,`Independent13,`Invoice,`Lanes,`Law31,`Ledger,`Mixed,`Mixed13,`Packing,`Paired36,`Prefix31,`Price36,`Probes36,`Random515,`RandomLanes,`Rates31,`Rates515,`Remark514,`Review36,`Reweight,`Schedule31,`Simultaneous36,`Sparse36,`Stage13,`Stages36,`Stitch31,`Strict31,`Sweep36,`System13,`Toll,`Two36,`Uniform36,`Variable36,`Volume,`Walk13,`Whole36,`Wide]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut localCount : Nat := 0
  let mut checked : NameSet := {}
  for m in project do
    unless modules.contains m do throwError "Missing import {m}"
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    unless project.contains m do continue
    count := count+1
    if #[`Accuracy211,`Exact35,`Joint35,`Scales53,`Monotone515].contains m then
      localCount := localCount+1
    checked := checked.insert m
    for a in ← Lean.collectAxioms name do
      unless allowed.contains a do throwError "Disallowed axiom {a} in {name}"
  unless count == 3479+localCount && localCount > 0 do throwError "Incomplete audit {count}"
  logInfo m!"Recursive audit passed for {count} declarations, {localCount} new, {project.size} proof modules including import-only roots. Allowed {allowed}."
#print Base513.Valid
#print Base513.Result
#check Base513.square
#check Base513.balanced
#check Base513.cost
#check Rates515.randomized
#check Walk13.mixed
#print axioms Base513.balanced
#print axioms Base513.cost
#print axioms Rates515.randomized
#print axioms Walk13.mixed
#print axioms Hierarchy.Source.at_scale
#print axioms Hierarchy.Source.mixed_scales
#print axioms Hierarchy.Source.beta_scales
#print axioms Hierarchy.High.at_scale
#print axioms Endpoints35.both
#print axioms Endpoints35.excess
#print axioms Endpoints35.local_purchase
#print axioms Hierarchy.Upper.Emulator.integer_emulator
#print axioms Hierarchy.Upper.Emulator.tail
