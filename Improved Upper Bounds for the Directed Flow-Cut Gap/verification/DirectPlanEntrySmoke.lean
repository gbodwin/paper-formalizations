import DirectedFlowCutGap.DirectPlanEntry

open DirectedFlowCutGap BinaryArithmetic BinaryRational DirectPlanEntry

def main : IO Unit := do
  for s in [[],[true]] do
    for t in [[],[false,true]] do
      unless (vertex s [true] t).isNone && (edge s [true] t).isNone do
        throw (IO.userError "malformed input accepted")
  IO.println "PASS eight malformed graph and tape combinations"
  let chain : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let solve := vertex (PhysicalSourceDispatch.input chain) [true,false]
  for t in [[],[true,false,true],[true,true,false,false]] do
    unless solve t == some (MeasuredPairedOutputCodec.vertex ⟨3,.cut #v[false,true,false],t⟩).1 do
      throw (IO.userError "vertex frame mismatch")
  IO.println "PASS three positive-price chain tapes, high zero confidence bit, no draws"
  let arc : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,zero,zero,zero]⟩
  let runEdge := edge (EncodedEdgeInput.encode arc) []
  for t in [[],[true,false,true]] do
    unless runEdge t == some (MeasuredPairedOutputCodec.edge ⟨2,.cut #v[#v[false,true],#v[false,false]],t⟩).1 do
      throw (IO.userError "edge frame mismatch")
  IO.println "PASS two zero-price edge tapes, no draws"
