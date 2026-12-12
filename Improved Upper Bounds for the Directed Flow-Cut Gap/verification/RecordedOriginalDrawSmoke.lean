import DirectedFlowCutGap.RationalLeastFactorLiteralDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let edge : Finset (Fin 2 × Fin 2) := {(0,1)}
  let chosen := RationalLeastFactorLiteralDraw.executeRecorded A w [true] [false,true]
  let rejected := RationalLeastFactorLiteralDraw.executeRecorded A w [true] [true,false]
  unless chosen.cut == some edge && chosen.rest == [true] && chosen.used == 1 && chosen.steps > 0 &&
      rejected.cut.isNone && rejected.rest == [false] && rejected.used == 1 && rejected.steps > 0 do
    throw (IO.userError "recorded original-input draw mismatches literal result or suffix")
  IO.println "PASS measured original-input draw preserves selected edge, rejection, reads and suffix"
