import Paper
import Lean
set_option autoImplicit false
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`Count, `Blocks, `Prune, `Projection, `Thinning, `Lift, `Regular, `Clean, `Dense, `Extremal, `DPWalk, `DPBest, `DPOwner, `DPTable, `DPSize, `DPPrune, `DPTrim, `DPDistance, `DPUniform, `DPSigned, `DPBoundary, `DPRoutes, `DPPrepare, `DPCharge, `DPShift, `DPRefine, `DPHop, `DPPotential, `DPReprice, `DPExact, `DPStatement, `IndForce, `IndChain, `IndCut, `IndBoard, `IndDecode, `IndUnique, `IndWitness, `IndExtremal, `IndPad, `IndFloor, `IndSpine, `Appendix, `Jumps, `OneSide, `Bands, `Growth, `Sharp, `Grid, `Padding, `Ranking, `Final, `PairBudget, `Envelope, `Plateau, `Transfer, `Detour, `Routes, `Local, `Groups, `Protected, `Baseline, `FiftyOne, `Returns, `Choosing, `Charge, `Residue, `Draw, `Alter, `Masks, `Supports, `Compare, `Layers, `Words, `Catalogues, `Weighted, `Windows, `Corridors, `Staircase, `Sums, `Painting, `Packets, `FanGeometry, `Links, `Corner, `FanCount, `Shadow, `Removal, `FanBound, `FanWindow, `Cross, `WingCount, `Independent, `Induced, `TripleRows, `RowsBound, `Quartets, `TwoWay, `DistinctPath, `OrderedRing, `OrderedCount, `Moment, `WalkSum, `Mirrors, `Segments, `Closed, `Weights, `Endpoints, `Enclosure, `ChargeLevels, `EndsCost, `Subdivision, `PairMoment, `Across, `TripleSlots, `Permute, `TripleSum, `Itinerary, `CorridorStep, `DoubleContact, `ContactSlots, `RichPairs, `LowDegree, `LowCount, `Branches, `Sweep, `Funnel, `FreshEdge, `Front, `ExpandFront, `BranchHeight, `FlatColumn, `BranchCost, `IterWindow, `LongWing, `Lead, `Alignment, `Tariff, `PotentialHop, `Tails, `Suborder, `ProductHop, `Scatter, `Halve, `Islands, `HopBand, `AllHop, `HopWindow, `ForcedHop, `ExactPrices, `Wires, `ExchangeCost, `Alternative, `Separate, `Slope, `SupportPrice, `LinearHop, `Foreign, `Discount, `Extend, `Rigidity, `ExactCone, `Scope, `Exceptions, `Damage, `OrderedPrices, `Fibers, `FiberCount, `Roads, `ShortestRoad, `WrapRoad, `FoldRoad, `LinkRoad, `MergeRoad, `Failing, `Retire, `KeepRows, `RatioRows, `BigBand, `CoreWindow, `PriceLists, `CompressPrices, `ScalarRoute, `RealEquiv, `WitnessPrice, `Component, `ChangePoint, `AcyclicCore, `AcyclicPrice, `BackPath, `BackSplit, `BackYield, `BackPack, `BackCheck, `BackExample, `EndLayers, `EndFan, `SampleLoad, `SamplePay, `SampleStep, `PackCut, `PackDebt, `PackExtract, `PackPotential, `PackDrift, `PackRounds, `PackFlip, `PackFactor, `PackPair, `PackReach, `PackGreedy, `PackTicket, `PackWaste, `PackExpand, `PackArm, `PackBlock, `PackYield, `PackLines, `PackSlope, `PackPower, `GapChannel, `GapGate, `GapLedger, `GapPaint, `GapClosed, `GapMoment, `LinkUnit, `LinkGraph, `LinkOrders, `LinkEnds, `LinkCount, `LinkWindow, `LinkAbsorb, `OnlineGame, `OnlineRoute, `OnlineFront, `OnlineRecord, `OnlineAppend, `OnlinePrior, `OnlineBook, `OnlineUpper, `OnlineChain, `OnlineCompel, `OnlineSort, `OnlineRows, `OnlineForce, `OnlineExact, `OnlineMaximum, `OnlineFloor, `OnlineOrder, `OnlinePairs, `OnlineLift, `OnlineEstimate, `OnlineScale, `OnlineBands, `OnlineFill, `OnlineDag, `OnlineArea, `OnlineBridge, `OnlineFinal, `StrongSplit, `StrongCore, `StrongBounds, `StrongRecord, `StrongClean, `StrongDifference, `StrongHypothesis, `StrongCycle, `OrdinaryFork, `OrdinaryCount, `OrdinaryComparison, `OrdinaryImpact, `OffBase, `OffLower, `OffOwner, `OffUpper, `OffCanonical, `OffShortcut, `OffOracle, `OffTriples, `BitBook, `BitIntervals, `BitUpper, `ProductArc, `ProductCount, `LayerPick, `LayerRobust, `CutRatio, `SteinerFlow, `CoverSwap, `StretchPrefix, `StretchReplay, `StretchBounds, `StretchGap, `FiniteCycle, `FiniteBall, `FiniteExpansion, `FiniteChannel, `FiniteLedger, `FiniteMoment, `FiniteLocal, `OriginPaint, `OriginPairs, `OriginSelect, `OriginPrune, `OriginBudget, `OriginLedger, `OriginCore, `OriginFinite, `OriginFork, `OriginFreedom, `OriginBypass, `OriginExample, `OriginSplice, `OriginWindow, `OriginGuard, `OriginMatching, `OriginEndpoint, `OriginIndependent, `OriginNetwork, `OriginPolicy, `OriginProduct, `OriginDisplay, `WingMark, `WingCover, `WingScale, `WingPeel, `WingCore, `WingFold, `WingBoard, `WingFour, `WingOption, `WingOptionalClean, `WingContact, `WingLinear, `WeightedCosts, `WeightedPacket, `WeightedUpper, `WeightedKeys, `WeightedRows, `WeightedFinal, `MatchingCut, `MatchingOrient, `MatchingBlocks, `MatchingTransfer, `MatchingChunks, `MatchingRows, `MatchingReserve, `MatchingGap, `ForwardWindows, `ForwardPairs, `SampleTables, `SampleEvents, `SampleMass, `SampleVolume, `SampleDyadic, `SampleMoment, `SampleAlternatives, `SampleBalance, `SampleScales, `SamplingFinal, `Density, `FlowModel, `FlowGraph, `FlowAssemble, `FlowFinal, `JoinFlow, `JoinGap, `NetworkModel, `NetworkWalk, `NetworkEdge, `NetworkSpace, `NetworkLP, `NetworkBoth, `FiniteScope, `FiniteReach, `ProductColor, `ProductCover, `ProductLayers, `ProductMargin, `ProductScale, `ProductExists, `ProductFinal, `ProductPaths, `ProductWeak, `ProductDual, `Fraction, `Affine, `LinearRoot, `LPEnds, `BranchLP, `LPOptimum, `LPClear, `LPSums, `LPFlow, `RouteLoad, `RouteValue, `LPIsolates, `LPOriginal, `PolyDerivative, `PolyThird, `PolyOrder, `PolyBoard, `KeepMass, `KeepBudget, `PolyStart, `PolyBound, `PolySmall, `FiniteBoth, `FiniteTwo, `CountTuples, `CountRows, `FiniteUpper, `LayerDraws, `DrawWindow, `DrawGroup, `DrawMoment, `DrawFinal, `SimplePaths, `PathsGap, `LastVertex68, `TerminalG, `ThirdCutoff, `LPCatalogue, `LPColumn, `LPFactor, `Serving68, `Weighted66, `CircularCuts, `EndpointTransfer, `SourceWitness, `SourceMoment, `Matching51, `FeasibleInputs, `VertexTerminals, `ApprovedInputs]
  let mut indices : NameSet := {}
  for root in roots do indices := indices.insert root
  let mut counts : NameMap Nat := {}
  let mut seen : NameSet := {}
  for (name,ci) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let some root := modules[index.toNat]? | continue
    unless indices.contains root do continue
    counts := counts.insert root (((counts.find? root).getD 0)+1)
    if ci.isUnsafe then throwError "Unsafe constant: {name}"
    if ci.type.hasSorry || (ci.value? true).any (·.hasSorry) then throwError "Placeholder: {name}"
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do throwError "Unapproved dependency {ax} via {name}"
      seen := seen.insert ax
  for root in roots do
    let some count := counts.find? root | throwError "Empty module {root}"
    if count == 0 then throwError "Empty module {root}"
  logInfo m!"{roots.size} modules, {counts.toList.foldl (fun n e => n + e.2) 0} declarations checked"
  logInfo m!"Allowed dependencies actually used: {seen.toList}"
#print axioms Bridge.Clean.LP.optimum
#print axioms Bridge.Clean.LP.clearAll
#print axioms Bridge.Clean.LP.maximum
#print axioms Bridge.Clean.LP.rationalFlow
#print axioms Bridge.Clean.LP.integral
#print axioms Bridge.Clean.LP.isolates
#print axioms Bridge.Clean.LP.full
#print axioms Bridge.Clean.Quadratic.lemma12
#print axioms Bridge.Clean.Quadratic.lemma13
#print axioms Bridge.Clean.Quadratic.originalSize
#print axioms Bridge.Clean.Quadratic.sampled
#print axioms Bridge.Clean.Quadratic.theorem11
#print axioms Bridge.Clean.Quadratic.Binary.twoCuts
#print axioms Bridge.Clean.Quadratic.Binary.bridge
#print axioms Bridge.Clean.Budget.lemma76
#print axioms Bridge.Clean.Budget.subsample
#print axioms Bridge.Clean.Budget.inclusion
#print axioms Bridge.Clean.Budget.cutoffTwo
#print axioms Bridge.Clean.Budget.rowBound
#print axioms Bridge.Clean.Budget.colBound
#print axioms Bridge.Clean.Budget.theorem7
#print axioms Bridge.Clean.Probability.window
#print axioms Bridge.Clean.Probability.group
#print axioms Bridge.Clean.Probability.moment
#print axioms Bridge.Clean.Probability.lemma57
#print axioms Bridge.Clean.Probability.scale57
#print axioms Bridge.Clean.Paths.fromSupport
#print axioms Bridge.Clean.Paths.exactGap
#print axioms Bridge.Clean.Paths.theorem6
#print axioms Bridge.Clean.Paths.lemma68
#print axioms Bridge.Clean.Budget.theorem83
#print axioms Bridge.Clean.LP.finiteColumns
#print axioms Bridge.Clean.LP.best
#print axioms Bridge.Clean.LP.paper
#print axioms Bridge.Clean.Paths.serves68
#print axioms Bridge.Clean.Paths.starts68
#print axioms Bridge.Clean.LP.support66
#print axioms Bridge.Clean.LP.price66
#print axioms Bridge.Clean.LP.buy66
#print axioms Bridge.Clean.LP.low66
#print axioms Bridge.Clean.Quadratic.slots
#print axioms Bridge.Clean.Quadratic.short
#print axioms Bridge.Clean.Quadratic.arbitraryCuts
#print axioms Bridge.Clean.FiniteScope.printed
#print axioms Bridge.Clean.FiniteScope.lemma50
#print axioms Bridge.Clean.FiniteScope.ordinary51
#print axioms Bridge.Clean.FiniteScope.ordered51
#print axioms Bridge.Clean.Sampling.upper23
#print axioms Bridge.Clean.Sampling.compare23
#print axioms Bridge.Clean.Sampling.absorb25
#print axioms Bridge.Clean.Sampling.lemma25
#print axioms Bridge.Clean.FiniteScope.narrowMatching
#print axioms Bridge.Clean.FiniteScope.orderedMatching
#print axioms Bridge.Clean.Feasibility.multicut
#print axioms Bridge.Clean.Feasibility.sparse
#print axioms Bridge.Clean.Feasibility.steiner
#print axioms Bridge.Clean.Feasibility.possible
#print axioms Bridge.Clean.Feasibility.singleArc
#print axioms Bridge.Clean.Feasibility.vertex
#print axioms Bridge.Clean.Feasibility.footnote16
#print axioms Bridge.Clean.Approved.terminalZero
#print axioms Bridge.Clean.Approved.cutDomains
#print axioms Bridge.Clean.Approved.zeroTerminal
#print axioms Bridge.Clean.Approved.dsfDomain
