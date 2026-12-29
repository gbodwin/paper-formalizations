import Budget56
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for target in #[`JointCover, `Color, `Fabric, `Grid, `Pad, `Bounds, `Paper, `Potential, `Decompose, `Pack, `Neighborhood, `SparseHost, `Transfer, `Traces, `Ports, `Match, `Degree, `Tree, `Moving, `Slices, `PortCut, `Rigidity, `Uniform, `Regime, `Aligned, `Fill, `Pointwise, `Ceiling, `FixedSize, `Literal, `Implication, `Stage, `Run, `Regulated, `Calls, `Peel, `Algorithm, `Cycles, `Biclique, `Forced, `GirthScale, `Consequence, `Saturation, `Comparison, `Ordinary, `GirthResult, `Components, `HostSample, `Factorial, `ProductLaw, `RoundedPaths, `PathSupport, `RandomCover, `RandomStage, `RandomRun, `SamplingAudit, `RandomSpanner, `Approximate, `Coins, `Exponential, `LocalGraph, `DenseLaw, `MixBank, `Mixing, `LocalRouter, `GoodSample, `PathUnion, `Sparsify, `Calibration, `FlowSupply, `Conditioning, `TwoStage, `Balance, `Inventory, `Contraction, `WalkSelect, `WalkRouter, `Exposure, `Banks, `BridgeLaw, `ThreeHop, `Extension, `WalkTransfer, `SparseFamily, `Tagged, `JointWalk, `SignedSum, `Center, `Cancel, `Explore, `Toll, `Moment, `Dyadic, `Frequency, `Deviation, `RowAction, `Contracted, `TraceLaw, `TraceScale, `SparseCalls, `ThinFamily, `LogRange, `TraceTransfer, `ClusterLaw, `ClusterTags, `ClusterStage, `Patterns, `RenameEdges, `Branch, `ComparisonTree, `MatchedMoment, `Scalar, `ScalarMoment, `Lattice, `Approx, `Bilinear, `NetTrace, `NetForms, `DenseMoment, `SharpMoment, `SharpLaw, `SharpScale, `Couple, `ProductER, `DoubleRoute, `RationalScale, `RandomGraph, `MixedLaw, `Reindex, `MixedCover, `MixedStage, `Cells, `PrefixLaw, `BinaryLaw, `Tickets35, `Deficit35, `Normalize35, `Sample35, `Union35, `Section35, `Row36, `Extract36, `Split36, `Loops36, `Project36, `Menu36, `Loss36, `Apply36, `Stage36, `Stack36, `Suffix36, `Roads37, `Usage37, `Stub37, `Scale37, `Average37, `Mirror37, `Counter37, `Simple37, `Objective37, `Call37, `Rational37, `Encode37, `Exact37, `Join38, `Virtual38, `Transfer38, `Round38, `Sequence38, `Sparse38, `Absence38, `Variance38, `Failure38, `Couple38, `Band38, `Host38, `Batch38, `Radix46, `Tape46, `Lottery46, `Stages46, `Budget46, `Costs46, `Joint46, `Driver46, `Batch, `HostScale, `Pair47, `Cover47, `Residual47, `Embed47, `Schedule47, `Simultaneous47, `Joint47, `Scale47, `Split27, `Barrier27, `Greedy27, `Rounds27, `Assembly27, `Layers28, `Charges28, `Passage28, `Short28, `Bridge28, `Scale28, `Cover28, `Historic48, `Failure48, `Rates48, `Arithmetic48, `Witness48, `Local48, `Limit48, `Repair48, `Normalize48, `Blocks49, `Toll49, `Expand49, `Forced49, `Example49, `Singleton49, `Prune49, `Schedule49, `Repair49, `Gate49, `Uniform49, `Together49, `Depth51, `Balls51, `Price51, `Window51, `Limits51, `Joint51, `Assign51, `Direct51, `Uniform51, `Repair52, `Halve52, `Greedy52, `Wave52, `Solve52, `Star52, `Tagged52, `Rate52, `Attempt52, `Cover53, `Law53, `Drive53, `Uniform53, `Live53, `Work53, `Budget53, `Slab53, `Series53, `Picker53, `Finish53, `Dial54, `Price54, `Run54, `Conditional54, `Selector54, `Same54, `Pass55, `Pack55, `Joint55, `Pieces55, `Law55, `Overlap55, `Cover55, `Apply55, `Bound55, `Shift39, `Front39, `Optimal39, `Separate55, `Oracle55, `Loop55, `Splice55, `Exchange55, `Clear55, `Chart56, `Power56, `Charge56, `Service56, `Sweep56, `Deletion56, `Numbers56, `Price56, `Tune56, `Split56, `Pick56, `Run56, `Result56, `Work56, `Tapes56, `Budget56] do
    let mut count : Nat := 0
    let mut seen : Array Name := #[]
    for (n, ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? n then
        if modules[idx.toNat]? == some target then
          count := count + 1
          if ci.isUnsafe then throwError "unsafe declaration {n}"
          if ci.type.hasSorry then throwError "placeholder in type {n}"
          if let some val := ci.value? (allowOpaque := true) then
            if val.hasSorry then throwError "placeholder in body {n}"
          for ax in ← Lean.collectAxioms n do
            unless allowed.contains ax do throwError "unexpected axiom {ax} in {n}"
            unless seen.contains ax do seen := seen.push ax
    if count == 0 then throwError "empty target module {target}"
    total := total + count
    logInfo m!"{target} checked {count} declarations including private and generated ones, recursive axioms {seen}"
  logInfo m!"Total declarations checked {total}"

#check Pure56.universal
#print axioms Pure56.universal
#check Pure56.bins
#print axioms Pure56.bins
#check Pure56.sweep
#print axioms Pure56.sweep
#check Pure56.trial
#print axioms Pure56.trial
#check Pure56.physical
#print axioms Pure56.physical
#check Pure56.exactPrice
#print axioms Pure56.exactPrice
#check Pure56.root_cap
#print axioms Pure56.root_cap
#check Pure56.boundPrice
#print axioms Pure56.boundPrice
#check Pure56.decompose
#print axioms Pure56.decompose
#check Pure56.theorem13
#print axioms Pure56.theorem13
#check Pure56.theorem14
#print axioms Pure56.theorem14
#check Pure56.polynomial
#print axioms Pure56.polynomial
#check Pure56.tapes
#print axioms Pure56.tapes
#check Pure56.fullBudget
#print axioms Pure56.fullBudget
