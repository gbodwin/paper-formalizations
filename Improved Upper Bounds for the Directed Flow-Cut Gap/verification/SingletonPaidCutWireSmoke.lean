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
    unless cut == paidUnit && rest == tape do
      throw (IO.userError "the structural shortcut changed its cut or unread tape")
  | _ => throw (IO.userError "the two-hop certified singleton was refused")
  IO.println "PASS the residual two-hop route certifies the factor-one paid cut without a profile or tape read"
