import DirectedFlowCutGap.EdgeFactorWeakConnectivityCheck

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)

def main : IO Unit := do
  let disconnected : Adjacency 3 :=
    #v[#v[false,true,false],#v[false,false,false],#v[false,false,false]]
  let connected : Adjacency 3 :=
    #v[#v[false,true,false],#v[false,false,false],#v[false,true,false]]
  let empty : Adjacency 0 := #v[]
  unless !EdgeFactorWeakConnectivity.check disconnected &&
      EdgeFactorWeakConnectivity.check connected && EdgeFactorWeakConnectivity.check empty do
    throw (IO.userError "the exact-factor support check misclassified weak connectivity")
  IO.println "PASS weak connectivity across both arc orientations, a disconnected support, and the empty graph"
