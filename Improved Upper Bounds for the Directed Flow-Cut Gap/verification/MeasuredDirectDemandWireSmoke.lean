import DirectedFlowCutGap.MeasuredDirectDemandWire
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
  let measured := MeasuredDirectDemandWire.run source tape
  let packed := MeasuredDirectDemandWire.packedRun source tape
  unless packed.1 == measured.1 && 0 < packed.2 do
    throw (IO.userError s!"{label}: addressed frame disagrees or charge is zero")
  IO.println s!"PASS {label}: addressed frame matches, charge {packed.2}"
  unless measured.1 == DirectDemandWire.run source tape && 0 < measured.2 do
    throw (IO.userError s!"{label}: measured frame disagrees or charge is zero")
  let some ⟨_,.cut mask,unread⟩ :=
    measured.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError s!"{label}: no cut frame")
  unless mask.toList.map Vector.toList == expected && unread == tape do
    throw (IO.userError s!"{label}: wrong cut or tape")
  IO.println s!"PASS {label}: source bits {source.length}, cut {expected}, unread tape {unread}, charge {measured.2}"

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
  let declined := [("uncut detour",EncodedEdgeInput.encode shortcutAndDetour),
    ("self demand",EncodedEdgeInput.encode {positive with demands := [(0,0)]}),
    ("malformed source",[])]
  for (label,source) in declined do
    let reached := MeasuredDirectDemandWire.run source tape
    let packed := MeasuredDirectDemandWire.packedRun source tape
    unless packed.1.isNone && 0 < packed.2 do
      throw (IO.userError s!"{label}: unexpected addressed acceptance or unpaid decline")
    IO.println s!"PASS {label}: addressed branch declined, charge {packed.2}"
    unless reached.1.isNone && (DirectDemandWire.run source tape).isNone && 0 < reached.2 do
      throw (IO.userError s!"{label}: unexpected acceptance or unpaid decline")
    IO.println s!"PASS {label} declined, charge {reached.2}"
  checkFamily
