import DirectedFlowCutGap.RationalLeastFactorLiteralDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let unit : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let edge : Finset (Fin 2 × Fin 2) := {(0,1)}
  let draw := RationalLeastFactorLiteralDraw.execute unit w
  unless draw [true] [false] == some edge &&
      (draw [true] [true]).isNone &&
      draw [false,true] [true,false] == some edge &&
      (draw [true] []).isNone do
    throw (IO.userError "full literal least-factor draw failed")
  IO.println "PASS original unit-edge input computes its certificate and draws the valid edge"
  IO.println "PASS the full literal draw retains rejection, retry and exhausted-tape outcomes"
