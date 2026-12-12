import DirectedFlowCutGap.RationalLeastFactorLiteralDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let unit : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let some cert := RationalLeastFactorBuild.build unit w
    | throw (IO.userError "no exact certificate")
  let trials := [true,true]
  let limit := RationalLeastFactorLiteralDraw.tapeBudget cert trials
  let observed := (List.range 8).map fun i =>
    RationalLeastFactorLiteralDraw.execute unit w trials [i.testBit 0,i.testBit 1,i.testBit 2]
  unless limit == 3 && observed.count none == 1 && observed.count (some {(0,1)}) == 7 do
    throw (IO.userError "three-trial literal distribution disagrees with its bound")
  IO.println "PASS three fair bits on the unit edge yield seven valid cuts and one no-cut outcome"
