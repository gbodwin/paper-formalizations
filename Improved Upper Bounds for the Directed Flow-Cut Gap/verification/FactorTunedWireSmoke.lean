import DirectedFlowCutGap.RationalTunableEdgeWire
import DirectedFlowCutGap.MeasuredDirectDemandClosure

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def pathGraph : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def halfWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => ⟨[true],[false,true],by decide⟩

private def quarterWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => ⟨[true],[false,false,true],by decide⟩

private def threeVertexThresholds : RationalTunableEdgeWire.Catalogue := fun _ =>
  Vector.ofFn fun index => if index.val = 0 then some ⟨1,true⟩ else some ⟨3/2,true⟩

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode pathGraph halfWeights
  let rest : Bits := [true,false,true,false]
  let width := FairBitWords.width 17
  let tape := List.replicate width false ++ rest
  let demands := RationalEdgeThresholds.demands pathGraph halfWeights
  match RationalTunableEdgeWire.prepareActual threeVertexThresholds 1 source,
      RationalTunableEdgeWire.prepareFactorTuned threeVertexThresholds 1 source with
  | some ⟨3,old⟩, some ⟨3,history⟩ =>
    unless old.cuts.length == 25 && history.cuts.length == 17 &&
        history.cuts.all
          (fun cut => (MeasuredDirectDemandClosure.packedChecks pathGraph demands (DirectDemandWire.mask cut)).1) do
      throw (IO.userError "the literal factor-tuned family did not preserve demands at its shorter horizon")
  | _,_ => throw (IO.userError "the literal path did not pass the two factor lookups")
  match RationalTunableEdgeWire.drawFactorTuned threeVertexThresholds 1 source 1 tape with
  | some ⟨3,some ((some cut,_),(suffix,used))⟩ =>
    unless (MeasuredDirectDemandClosure.packedChecks pathGraph demands (DirectDemandWire.mask cut)).1 &&
        suffix == rest && used == width do
      throw (IO.userError "the literal factor-tuned draw changed the required path cut or unread tape")
  | _ => throw (IO.userError "the literal factor-tuned draw did not accept index zero")
  IO.println "PASS literal two-step horizon 25 to 17, every original demand checked, exact unread tape"
  let inaccessible : RationalTunableEdgeWire.Catalogue := fun _ => panic! "unexpected factor-tuned profile access"
  let small := MeasuredRescaleWire.encode pathGraph quarterWeights
  match RationalTunableEdgeWire.drawFactorTuned inaccessible 1 small 1 (false::rest) with
  | some ⟨3,some ((some cut,_),(suffix,1))⟩ =>
    unless cut.card == 0 && suffix == rest do
      throw (IO.userError "the below-unit source changed the singleton cut or unread tape")
  | _ => throw (IO.userError "the below-unit source failed to draw from the singleton")
  unless (RationalTunableEdgeWire.drawFactorTuned inaccessible 0 source 1 tape).isNone &&
      (RationalTunableEdgeWire.drawFactorTuned inaccessible 1 [true] 1 tape).isNone do
    throw (IO.userError "the literal factor-tuned draw accepted malformed input or multiplier zero")
  IO.println "PASS below-unit singleton, malformed source and zero multiplier all skip the profile"
