import DirectedFlowCutGap.DirectDemandWire
import DirectedFlowCutGap.DirectDemandFactor

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def positive : EncodedEdgeInput.Input 2 :=
  ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩

private def matrixWithDetour : Vector (Vector Bool 3) 3 :=
  #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]

private def positiveCosts : Vector Fraction 9 :=
  #v[one,one,one,one,one,one,one,one,one]

private def shortcutAndDetour : EncodedEdgeInput.Input 3 :=
  ⟨matrixWithDetour,[(0,2)],positiveCosts⟩

private def enoughDirectArcs : EncodedEdgeInput.Input 3 :=
  ⟨matrixWithDetour,[(0,2),(0,1),(0,1)],positiveCosts⟩

private def checkCut {n : Nat} (label : String) (D : EncodedEdgeInput.Input n)
    (expected : List (List Bool)) (tape : Bits) : IO Unit := do
  let source := EncodedEdgeInput.encode D
  let some ⟨_,.cut mask,unread⟩ :=
    (DirectDemandWire.run source tape).bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError s!"{label}: no cut frame")
  unless mask.toList.map Vector.toList == expected && unread == tape do
    throw (IO.userError s!"{label}: wrong cut or tape")
  IO.println s!"PASS {label}: source bits {source.length}, cut {expected}, unread tape {unread}"

private def checkFamily : IO Unit := do
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let chain : Vector (Vector Bool 3) 3 :=
    #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let weights : RationalEdgeThresholds.Weights 3 :=
    #v[#v[zero,one,zero],#v[zero,zero,one],#v[zero,zero,zero]]
  let light : RationalEdgeThresholds.Weights 3 :=
    #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let some [cut] := DirectDemandFactor.family chain weights |
    throw (IO.userError "the threshold family did not recognize compulsory arcs")
  unless cut == {((0 : Fin 3),(1 : Fin 3)),(1,2)} &&
      (DirectDemandFactor.family chain light).isNone do
    throw (IO.userError "incorrect threshold singleton or light-path fallback")
  IO.println "PASS threshold singleton keeps both compulsory arcs and declines the half-weight path"

def main : IO Unit := do
  let tape := [true,false,true,false]
  checkCut "positive-price direct demand" positive [[false,true],[false,false]] tape
  checkCut "duplicate demands, detour cut by forced arc" enoughDirectArcs
    [[false,true,true],[false,false,false],[false,false,false]] tape
  checkCut "no demands" {positive with demands := []} [[false,false],[false,false]] tape
  unless (DirectDemandWire.run (EncodedEdgeInput.encode shortcutAndDetour) tape).isNone &&
      (DirectDemandWire.run (EncodedEdgeInput.encode {positive with demands := [(0,0)]}) tape).isNone &&
      (DirectDemandWire.run [] tape).isNone do
    throw (IO.userError "the branch accepted an uncut detour, a self demand, or malformed source")
  IO.println "PASS uncut detour, self demand and malformed source all declined"
  checkFamily
