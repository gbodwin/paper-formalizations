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

private def threeVertexThresholds : RationalTunableEdgeWire.Catalogue := fun _ =>
  Vector.ofFn fun index => if index.val = 0 then some ⟨1,true⟩ else some ⟨3/2,true⟩

private def dense : Adjacency 6 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def lightWeights : RationalEdgeThresholds.Weights 6 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => ⟨[true],[true,false,false,true,true],by decide⟩

private def suppliedFactorTwo : RationalTunableEdgeWire.Catalogue := fun _ =>
  Vector.ofFn fun index => if index.val < 2 then some ⟨1,true⟩ else none

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode pathGraph halfWeights
  let rest : Bits := [true,false,true,false]
  let demands := RationalEdgeThresholds.demands pathGraph halfWeights
  let paid := RationalFactorTunedResidual.paidEdges pathGraph halfWeights 1
  let some ⟨3,cuts⟩ := RationalTunableEdgeWire.preparePaidResidual threeVertexThresholds 1 source
    | throw (IO.userError "the original path did not pass the residual budget check")
  unless paid.card == 2 && 0 < cuts.length &&
      cuts.all (fun cut => cut == paid &&
        (MeasuredDirectDemandClosure.packedChecks pathGraph demands (DirectDemandWire.mask cut)).1) do
    throw (IO.userError "the paid path cuts changed the original demands")
  let width := FairBitWords.width cuts.length
  let tape := List.replicate width false ++ rest
  match RationalTunableEdgeWire.drawPaidResidual threeVertexThresholds 1 source 1 tape with
  | some ⟨3,some ((some cut,_),(suffix,used))⟩ =>
    unless cut == paid && suffix == rest && used == width do
      throw (IO.userError "the paid residual draw changed its cut or unread tape")
  | _ => throw (IO.userError "the paid residual draw did not accept index zero")
  IO.println s!"PASS exact three-vertex profile, two paid arcs, {cuts.length} slots and the original demanded cut with exact unread tape"
  let inaccessible : RationalTunableEdgeWire.Catalogue := fun _ => panic! "unexpected paid-residual profile access"
  let small := MeasuredRescaleWire.encode pathGraph quarterWeights
  match RationalTunableEdgeWire.drawPaidResidual inaccessible 1 small 1 (false::rest) with
  | some ⟨3,some ((some cut,_),(suffix,1))⟩ =>
    unless cut.card == 0 && suffix == rest do
      throw (IO.userError "the below-unit path changed the empty cut or unread tape")
  | _ => throw (IO.userError "the below-unit source did not draw from the singleton")
  unless (RationalTunableEdgeWire.preparePaidResidual inaccessible 0 source).isNone &&
      (RationalTunableEdgeWire.preparePaidResidual inaccessible 1 [true]).isNone do
    throw (IO.userError "the paid residual guard accepted malformed input or multiplier zero")
  IO.println "PASS below-unit singleton, malformed source and zero multiplier require no profile evaluation"
  let denseSource := MeasuredRescaleWire.encode dense lightWeights
  unless (RationalFactorTunedResidual.paidEdges dense lightWeights 2).card == 0 &&
      (RationalTunableEdgeWire.preparePaidResidual suppliedFactorTwo 2 denseSource).isNone do
    throw (IO.userError "the supplied factor did not lead to a refusal on the over-budget residual")
  IO.println "PASS the dense light-arc input declines when the supplied factor leaves an over-budget transformed residual"
