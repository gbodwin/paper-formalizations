import DirectedFlowCutGap.RationalTunableEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def six : Fraction := ⟨[true],[false,true,true],by decide⟩
private def half : Fraction := ⟨[true],[false,true],by decide⟩

private def dense : Adjacency 3 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def smallWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => six

private def pathGraph : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def pathWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => half

private def threeVertexThresholds : RationalTunableEdgeWire.Catalogue := fun _ =>
  Vector.ofFn fun i => if i.val = 0 then some ⟨1,true⟩ else some ⟨3/2,true⟩

def main : IO Unit := do
  let inaccessible : RationalTunableEdgeWire.Catalogue := fun _ => panic! "unexpected actual-budget profile access"
  let tape : Bits := [true,false,true,false]
  unless RationalEdgeDecomposition.originalTotal dense smallWeights == 1 &&
      RationalTunableEdgeFamily.adjustedTotal 1 dense smallWeights == 0 do
    throw (IO.userError "the retained-weight sum did not reflect the dropped arc lengths")
  match RationalTunableEdgeWire.drawActual inaccessible 1 (MeasuredRescaleWire.encode dense smallWeights) 1 (false::tape) with
  | some ⟨3,some ((some cut,_),(suffix,1))⟩ =>
    unless cut.card == 0 && suffix == tape do
      throw (IO.userError "the actual below-unit branch changed the empty cut or unread tape")
  | _ => throw (IO.userError "the actual below-unit branch did not return an empty cut")
  IO.println "PASS a dense unit-weight source has zero adjusted total, skips the profile, consumes one bit and retains the four-bit suffix"
  let source := MeasuredRescaleWire.encode pathGraph pathWeights
  let width := FairBitWords.width (RationalWeakFamily.edgeRounds 3 1)
  let drawTape := List.replicate width false ++ tape
  unless RationalTunableEdgeFamily.adjustedTotal 1 pathGraph pathWeights == 2 do
    throw (IO.userError "the retained path did not have its scaled original total")
  match RationalTunableEdgeWire.drawActual threeVertexThresholds 1 source 1 drawTape,
      RationalTunableEdgeWire.draw threeVertexThresholds 1 source 1 drawTape with
  | some ⟨3,some ((some cut,fee),(suffix,used))⟩, some ⟨3,some ((some old,oldFee),(oldSuffix,oldUsed))⟩ =>
    unless cut == old && decide (0 < cut.card) && fee == oldFee && suffix == oldSuffix && suffix == tape &&
        used == oldUsed && used == width do
      throw (IO.userError "the actual total disagreed with the old draw when no lengths were dropped")
  | _,_ => throw (IO.userError "the retained path did not select an original cut")
  IO.println "PASS matching exact budget queries preserve the complete path draw and unread tape"
  unless (RationalTunableEdgeWire.drawActual inaccessible 0 source 1 drawTape).isNone &&
      (RationalTunableEdgeWire.drawActual inaccessible 1 [true] 1 drawTape).isNone do
    throw (IO.userError "the actual-budget entry accepted zero precision or malformed input")
  IO.println "PASS malformed source and zero precision both skip the profile"
