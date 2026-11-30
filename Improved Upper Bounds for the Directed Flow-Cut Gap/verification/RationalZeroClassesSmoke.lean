import DirectedFlowCutGap.RationalZeroClasses

open DirectedFlowCutGap BinaryRational

private def paddedZero : Fraction := ⟨[false,false],[true,false],by decide⟩

def main : IO Unit := do
  let A : BinaryFractionalWalkOracle.Adjacency 4 :=
    #v[#v[false,true,true,true],#v[true,false,true,true],#v[false,false,false,true],#v[false,false,true,false]]
  let w : RationalEdgeThresholds.Weights 4 :=
    #v[#v[one,paddedZero,one,one],#v[zero,one,one,one],#v[one,one,one,zero],#v[one,one,paddedZero,one]]
  let classes := RationalZeroClasses.representatives A w
  unless classes.toList.map Fin.val == [0,0,2,2] do
    throw (IO.userError "the four-vertex input did not produce its two zero classes")
  IO.println "PASS mutual zero walks merge both pairs and retain the two distinct classes"
  let oneWay : BinaryFractionalWalkOracle.Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let weights : RationalEdgeThresholds.Weights 2 := #v[#v[one,zero],#v[zero,one]]
  unless (RationalZeroClasses.representatives oneWay weights).toList.map Fin.val == [0,1] do
    throw (IO.userError "a one-way zero arc merged two classes")
  IO.println "PASS a one-way zero arc leaves both classes distinct"
  let empty := RationalZeroClasses.representatives (#v[] : BinaryFractionalWalkOracle.Adjacency 0) #v[]
  unless empty.toList.isEmpty do
    throw (IO.userError "an empty graph returned a representative")
  IO.println "PASS the empty graph returns no classes"
