import DirectedFlowCutGap.RationalTunableEdgeFamily
import DirectedFlowCutGap.MeasuredDirectDemandClosure

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def graph : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
private def half : Fraction := ⟨[true],[false,true],by decide⟩
private def weights : RationalEdgeThresholds.Weights 3 := Vector.ofFn fun _ => Vector.ofFn fun _ => half

def main : IO Unit := do
  let old := RationalTunableEdgeFamily.family 1 graph weights 2
  let new := RationalTunableEdgeFamily.factorTunedFamily 1 graph weights 2
  let demands := RationalEdgeThresholds.demands graph weights
  unless 0 < new.cuts.length && new.cuts.length < old.cuts.length &&
      new.cuts.length == RationalWeakFamily.factorRounds 3 1 2 do
    throw (IO.userError "the factor-tuned recurrence did not use the shorter exact horizon")
  unless new.cuts.all (fun X => (MeasuredDirectDemandClosure.packedChecks graph demands (DirectDemandWire.mask X)).1) do
    throw (IO.userError "a shorter-horizon row failed an original threshold demand")
  IO.println s!"PASS the two-step instance reduces the horizon from {old.cuts.length} to {new.cuts.length} with every original demand checked"
  let floorScale := 24
  let factor := 4
  let before := RationalWeakFamily.edgeRounds floorScale 1
  let after := RationalWeakFamily.factorRounds floorScale 1 factor
  unless after < before && after ≤ 2*6*(⌈RationalWeakFamily.edgeMagnitude floorScale 1⌉₊).size+1 do
    throw (IO.userError "the reciprocal floor-to-factor ratio did not bound the horizon")
  IO.println s!"PASS factor four reduces the generic horizon from {before} to {after}"
