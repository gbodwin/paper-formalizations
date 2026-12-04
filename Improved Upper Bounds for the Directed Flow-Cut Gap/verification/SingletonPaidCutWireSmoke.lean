import DirectedFlowCutGap.RationalTunableEdgeWire
import DirectedFlowCutGap.MeasuredDirectDemandClosure

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def pathGraph : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def halfWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => ⟨[true],[false,true],by decide⟩

private def quarterWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => ⟨[true],[false,false,true],by decide⟩

private def dense : Adjacency 6 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def lightWeights : RationalEdgeThresholds.Weights 6 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => ⟨[true],[true,false,false,true,true],by decide⟩

private def suppliedFactorTwo : RationalTunableEdgeWire.Catalogue := fun _ =>
  Vector.ofFn fun index => if index.val < 2 then some ⟨1,true⟩ else none

private def longPath : Adjacency 11 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (decide (u.val < 9) && v.val == u.val + 1) || (u == 10 && v == 10)

private def longWeights : RationalEdgeThresholds.Weights 11 :=
  Vector.ofFn fun u => Vector.ofFn fun _ =>
    if u == 10 then ⟨[true],[false,false,true,false,false,true,true],by decide⟩
    else ⟨[true],[true,false,false,true],by decide⟩

private def connectedThree : Adjacency 3 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def mixedWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if u == 0 && v == 1 then BinaryRational.one
    else ⟨[true],[false,true,false,true],by decide⟩

private def measuredCalls {n : Nat} (A : Adjacency n) (w : RationalEdgeThresholds.Weights n)
    (cuts : List (Finset (RationalExactEdgeOracle.Edge n))) : Nat :=
  let D := ChargedEdgeThresholdDemands.demands A w
  D.2 + (cuts.map fun cut =>
    (MeasuredDirectDemandClosure.packedChecks A D.1 (DirectDemandWire.mask cut)).2).sum

private def originalBudgetFee {n : Nat} (A : Adjacency n) (w : RationalEdgeThresholds.Weights n) : Nat :=
  let total := MeasuredUnitBudgetPreparation.arcMass A w
  let enough := BinaryRational.le BinaryRational.one total.1
  total.2 + enough.2 + 20*n*n + 12*n + 4

private instance : Inhabited MeasuredEdgeBudgetLookup.Entry := ⟨.never⟩

def main : IO Unit := do
  let inaccessible : RationalTunableEdgeWire.Catalogue := fun _ => panic! "unexpected singleton profile access"
  let source := MeasuredRescaleWire.encode pathGraph halfWeights
  let tape : Bits := [true,false,true,false]
  let paid := RationalFactorTunedResidual.paidEdges pathGraph halfWeights 1
  let demands := RationalEdgeThresholds.demands pathGraph halfWeights
  match RationalTunableEdgeWire.drawSingletonPaid inaccessible source tape with
  | some ⟨3,(cut,rest)⟩ =>
    unless cut == paid && cut.card == 2 && rest == tape &&
        (MeasuredDirectDemandClosure.packedChecks pathGraph demands (DirectDemandWire.mask cut)).1 &&
        !(RationalExactEdgeOracle.checkDemandCut pathGraph demands ∅) do
      throw (IO.userError "the singleton path changed the original cut or read the tape")
  | _ => throw (IO.userError "the singleton path was refused")
  IO.println "PASS two factor-one paid arcs meet the original path demand without querying the profile or reading tape"
  let small := MeasuredRescaleWire.encode pathGraph quarterWeights
  match RationalTunableEdgeWire.drawSingletonPaid inaccessible small [] with
  | some ⟨3,(cut,rest)⟩ =>
    unless cut.card == 0 && rest.isEmpty do
      throw (IO.userError "the below-unit draw changed its result")
  | _ => throw (IO.userError "the below-unit singleton was refused")
  unless (RationalTunableEdgeWire.drawSingletonPaid inaccessible [true] tape).isNone do
    throw (IO.userError "the singleton parser accepted malformed input")
  IO.println "PASS below-unit empty cut and malformed source skip the profile"
  let denseSource := MeasuredRescaleWire.encode dense lightWeights
  unless (RationalTunableEdgeWire.preparePaidResidual suppliedFactorTwo 2 denseSource).isNone do
    throw (IO.userError "the supplied-profile residual example did not exceed the transformed budget")
  match RationalTunableEdgeWire.drawSingletonPaid inaccessible denseSource tape with
  | some ⟨6,(cut,rest)⟩ =>
    unless cut.card == 0 && rest == tape do
      throw (IO.userError "the demand-free dense singleton changed its payload")
  | _ => throw (IO.userError "the demand-free dense singleton was refused")
  IO.println "PASS dense demand-free source skips the profile despite the separate supplied-factor budget refusal"
  let pathSource := MeasuredRescaleWire.encode longPath longWeights
  let pathDemands := RationalEdgeThresholds.demands longPath longWeights
  let unitPaid := RationalFactorTunedResidual.paidEdges longPath longWeights 1
  let factorPaid := RationalFactorTunedResidual.paidEdges longPath longWeights 2
  unless unitPaid.card == 0 && !(RationalExactEdgeOracle.checkDemandCut longPath pathDemands unitPaid) do
    throw (IO.userError "the long path did not require the supplied profile")
  match RationalTunableEdgeWire.drawSingletonPaid suppliedFactorTwo pathSource tape with
  | some ⟨11,(cut,rest)⟩ =>
    unless cut == factorPaid && cut.card == 9 && rest == tape do
      throw (IO.userError "the profile-backed fallback changed its paid cut or tape")
  | _ => throw (IO.userError "the profile-backed path was refused")
  IO.println "PASS a nine-edge demand path uses the supplied factor-two fallback and preserves the full tape"
  let mixed := MeasuredRescaleWire.encode connectedThree mixedWeights
  let paidUnit := RationalFactorTunedResidual.paidEdges connectedThree mixedWeights 1
  let residual := HeavyResidualSurplusQuota.remove connectedThree paidUnit
  unless paidUnit.card == 1 && !(residual[0][1]) && residual[0][2] && residual[2][1] &&
      RationalFactorTunedResidual.hasTwoHopCover residual do
    throw (IO.userError "the mixed graph did not require its certified two-hop route")
  match RationalTunableEdgeWire.drawSingletonPaid inaccessible mixed tape with
  | some ⟨3,(cut,rest)⟩ =>
    unless cut.card == 0 && rest == tape do
      throw (IO.userError "the structural shortcut changed its cut or unread tape")
  | _ => throw (IO.userError "the two-hop certified singleton was refused")
  IO.println "PASS the residual two-hop route returns the same empty cut without a profile or tape read"
  let measured := RationalFactorTunedResidual.singletonPaidWork (fun _ => inaccessible 3) pathGraph halfWeights
  unless measured.1 == some paid && measured.2 == measuredCalls pathGraph halfWeights [∅, paid] do
    throw (IO.userError "the factor-one path did not charge exactly two closure checks")
  IO.println s!"PASS factor-one demand scan and two closure checks, recorded work {measured.2}"
  let fallback := RationalFactorTunedResidual.singletonPaidWork (fun _ => suppliedFactorTwo 11) longPath longWeights
  unless fallback.1 == some factorPaid && fallback.2 == measuredCalls longPath longWeights [∅, unitPaid, factorPaid] do
    throw (IO.userError "the fallback did not charge exactly three closure checks")
  IO.println s!"PASS profile-backed demand scan and three closure checks, recorded work {fallback.2}"
  let measuredSmall := RationalFactorTunedResidual.singletonPaidWork (fun _ => inaccessible 3) pathGraph quarterWeights
  let measuredDense := RationalFactorTunedResidual.singletonPaidWork (fun _ => inaccessible 6) dense lightWeights
  let measuredMixed := RationalFactorTunedResidual.singletonPaidWork (fun _ => inaccessible 3) connectedThree mixedWeights
  unless measuredSmall == (some ∅, 0) && measuredDense == (some ∅, 0) && measuredMixed == (some ∅, 0) do
    throw (IO.userError "a skipped demand or closure stage still recorded work")
  IO.println "PASS below-unit and two-hop shortcuts return empty and record zero demand or closure work"
  let wire := RationalTunableEdgeWire.drawSingletonPaidWork inaccessible source tape
  unless wire.1 == some ⟨3,(paid,tape)⟩ &&
      wire.2 == (MeasuredRescaleWire.unpackPaid source).2 + measured.2 + 4 do
    throw (IO.userError "the measured singleton wire changed the cut or omitted parser work")
  IO.println s!"PASS singleton wire charges parser and closure stages, preserves full tape, work {wire.2}"
  let malformed : Bits := [true]
  let bad := RationalTunableEdgeWire.drawSingletonPaidWork inaccessible malformed tape
  unless bad.1.isNone && bad.2 == (MeasuredRescaleWire.unpackPaid malformed).2 + 3 do
    throw (IO.userError "the malformed singleton wire reached a later stage")
  IO.println s!"PASS malformed singleton wire records parser-only work {bad.2}"
  let structural := RationalTunableEdgeWire.drawSingletonPaidWork inaccessible mixed tape
  unless structural.1 == some ⟨3,(∅,tape)⟩ &&
      structural.2 == (MeasuredRescaleWire.unpackPaid mixed).2 + 4 do
    throw (IO.userError "the structural singleton wire charged a skipped demand or closure stage")
  IO.println s!"PASS two-hop singleton wire keeps all tape and records parser-only stages, work {structural.2}"
  let withBudget := RationalTunableEdgeWire.drawSingletonPaidBudgetWork inaccessible source tape
  unless withBudget.1 == wire.1 && withBudget.2 == wire.2 + originalBudgetFee pathGraph halfWeights do
    throw (IO.userError "the normal singleton wire changed its output or original-budget charge")
  IO.println s!"PASS normal singleton wire adds original budget work with exact cut and tape, work {withBudget.2}"
  let below := RationalTunableEdgeWire.drawSingletonPaidBudgetWork inaccessible small tape
  let shortcut := RationalTunableEdgeWire.drawSingletonPaidBudgetWork inaccessible mixed tape
  unless below.1 == some ⟨3,(∅,tape)⟩ &&
      below.2 == (MeasuredRescaleWire.unpackPaid small).2 + originalBudgetFee pathGraph quarterWeights + 4 &&
      shortcut.1 == structural.1 && shortcut.2 == structural.2 + originalBudgetFee connectedThree mixedWeights do
    throw (IO.userError "the earlier exits changed output or reached a weighted-demand stage")
  IO.println s!"PASS below-unit and two-hop wires add budget work only, work {below.2} and {shortcut.2}"
  let profileBacked := RationalTunableEdgeWire.drawSingletonPaidBudgetWork suppliedFactorTwo pathSource tape
  unless profileBacked.1 == some ⟨11,(factorPaid,tape)⟩ &&
      profileBacked.2 == (MeasuredRescaleWire.unpackPaid pathSource).2 +
        originalBudgetFee longPath longWeights + fallback.2 + 4 do
    throw (IO.userError "the exact supplied factor changed after reading the stored total")
  IO.println s!"PASS profile fallback reuses exact stored original total, work {profileBacked.2}"
  let guarded := RationalFactorTunedResidual.unitPaidTwoHopCover connectedThree mixedWeights
  let missed := RationalFactorTunedResidual.unitPaidTwoHopCover pathGraph halfWeights
  let packed := RationalFactorTunedResidual.packedTwoHopCover residual
  unless guarded.1 && guarded.1 == packed.1 && guarded.2 ==
      (MeasuredHeavyMask.scan connectedThree mixedWeights).2 + packed.2 + 4 &&
      !missed.1 && missed.1 ==
        RationalFactorTunedResidual.hasTwoHopCover (HeavyResidualSurplusQuota.remove pathGraph paid) do
    throw (IO.userError "factor-one mask or packed two-hop outcome changed")
  IO.println s!"PASS measured factor-one mask and exact two-hop guard, success/refusal work {guarded.2}/{missed.2}"
  let direct := RationalFactorTunedResidual.packedTwoHopCover connectedThree
  let missing := RationalFactorTunedResidual.packedTwoHopCover pathGraph
  unless direct.1 && !missing.1 && direct.1 == RationalFactorTunedResidual.hasTwoHopCover connectedThree &&
      missing.1 == RationalFactorTunedResidual.hasTwoHopCover pathGraph do
    throw (IO.userError "packed direct or missing reachability differed")
  IO.println s!"PASS packed guard checks diagonal, direct arcs and missing routes, work {direct.2}/{missing.2}"
  let table : Vector (Option RationalStrictBudget.Threshold) 2 := #v[some ⟨1,true⟩,some ⟨1,false⟩]
  let core := MeasuredEdgeBudgetLookup.pack table
  let exact := (MeasuredUnitBudgetPreparation.arcMass pathGraph halfWeights).1
  let lower := (MeasuredUnitBudgetPreparation.arcMass pathGraph quarterWeights).1
  let equal := RationalFactorTunedResidual.lookupStoredFactor core exact
  let below := RationalFactorTunedResidual.lookupStoredFactor core lower
  let above := RationalFactorTunedResidual.lookupStoredFactor core (⟨[false,true],[true],by decide⟩ : BinaryRational.Fraction)
  unless equal.1 == 1 && below.1 == 0 && above.1 == 2 &&
      equal.1 == UniversalEdgeBudgetProfile.lookup (n := 3) table (BinaryRational.decode exact).value &&
      equal.2 == (BinaryRawRational.decode exact).2 +
        (MeasuredEdgeBudgetLookup.lookup core (BinaryRawRational.decode exact).1).2 + 4 do
    throw (IO.userError "stored profile conversion or strict/inclusive endpoint changed")
  IO.println s!"PASS packed profile distinguishes below, strict and inclusive endpoints, work {below.2}/{equal.2}/{above.2}"
  let inaccessiblePacked : RationalTunableEdgeWire.PackedCatalogue :=
    fun _ => panic! "unexpected singleton profile access"
  let stagedTwoHop := RationalTunableEdgeWire.drawSingletonPaidPreparedWork inaccessiblePacked mixed tape
  let stagedUnit := RationalTunableEdgeWire.drawSingletonPaidPreparedWork inaccessiblePacked source tape
  let stagedBelow := RationalTunableEdgeWire.drawSingletonPaidPreparedWork inaccessiblePacked small tape
  let previousBelow := RationalTunableEdgeWire.drawSingletonPaidBudgetWork inaccessible small tape
  unless stagedTwoHop.1 == shortcut.1 && stagedTwoHop.2 == shortcut.2 + guarded.2 &&
      stagedUnit.1 == withBudget.1 && stagedUnit.2 == withBudget.2 + missed.2 &&
      stagedBelow == previousBelow do
    throw (IO.userError "the compositional guard changed the accepted cut, tape or reached stages")
  IO.println s!"PASS composed singleton guard charges only reached checks, work {stagedTwoHop.2}/{stagedUnit.2}/{stagedBelow.2}"
  let suppliedPacked : RationalTunableEdgeWire.PackedCatalogue :=
    fun n => MeasuredEdgeBudgetLookup.pack (suppliedFactorTwo n)
  let stagedFallback := RationalTunableEdgeWire.drawSingletonPaidPreparedWork suppliedPacked pathSource tape
  let fallbackGuard := RationalFactorTunedResidual.unitPaidTwoHopCover longPath longWeights
  let fallbackLookup := RationalFactorTunedResidual.lookupStoredFactor (suppliedPacked 11)
    (MeasuredUnitBudgetPreparation.arcMass longPath longWeights).1
  let stagedInvalid := RationalTunableEdgeWire.drawSingletonPaidPreparedWork inaccessiblePacked malformed tape
  unless stagedFallback.1 == profileBacked.1 &&
      stagedFallback.2 == profileBacked.2 + fallbackGuard.2 + fallbackLookup.2 &&
      stagedInvalid.1.isNone && stagedInvalid.2 == bad.2 do
    throw (IO.userError "the fallback or malformed wire changed its cut, tape or cost")
  IO.println s!"PASS composed fallback charges one stored-profile lookup and rejects malformed input, work {stagedFallback.2}/{stagedInvalid.2}"
  let paidMask := RationalFactorTunedResidual.paidMaskWork longPath longWeights 2
  let zeroMask := RationalFactorTunedResidual.paidMaskWork pathGraph halfWeights 0
  unless MeasuredCommonArcs.maskSupport paidMask.1.1 == factorPaid &&
      paidMask.1.2 == HeavyResidualSurplusQuota.remove longPath factorPaid &&
      (MeasuredCommonArcs.maskSupport zeroMask.1.1).card == 0 && zeroMask.1.2 == pathGraph do
    throw (IO.userError "the positive or zero measured paid mask changed")
  IO.println s!"PASS binary paid masks preserve factor-two support and zero-factor residual, work {paidMask.2}/{zeroMask.2}"
  let completeTwoHop := RationalTunableEdgeWire.drawSingletonPaidCompleteWork inaccessiblePacked mixed tape
  let completeUnit := RationalTunableEdgeWire.drawSingletonPaidCompleteWork inaccessiblePacked source tape
  let completeBelow := RationalTunableEdgeWire.drawSingletonPaidCompleteWork inaccessiblePacked small tape
  let unitMask := RationalFactorTunedResidual.paidMaskWork connectedThree mixedWeights 1
  let unitGuard := RationalFactorTunedResidual.packedTwoHopCover unitMask.1.2
  unless completeTwoHop.1 == stagedTwoHop.1 && completeUnit.1 == stagedUnit.1 &&
      completeBelow == stagedBelow && completeTwoHop.2 ==
        (MeasuredRescaleWire.unpackPaid mixed).2 + originalBudgetFee connectedThree mixedWeights +
          unitMask.2 + unitGuard.2 + 8 do
    throw (IO.userError "the fully measured candidate changed its early branch output or repeated the mask work")
  IO.println s!"PASS measured singleton shares its factor-one residual and preserves both early cuts, work {completeTwoHop.2}/{completeUnit.2}/{completeBelow.2}"
  let completeFallback := RationalTunableEdgeWire.drawSingletonPaidCompleteWork suppliedPacked pathSource tape
  let completeInvalid := RationalTunableEdgeWire.drawSingletonPaidCompleteWork inaccessiblePacked malformed tape
  unless completeFallback.1 == stagedFallback.1 && completeInvalid == stagedInvalid do
    throw (IO.userError "the measured factor-paid fallback changed its result or the malformed charge")
  IO.println s!"PASS measured factor-paid fallback preserves its full cut and tape, malformed parser-only; work {completeFallback.2}/{completeInvalid.2}"
