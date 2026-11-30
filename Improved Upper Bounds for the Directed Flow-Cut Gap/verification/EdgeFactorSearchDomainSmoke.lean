import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap EdgeFactorSearchDomain

def main : IO Unit := do
  let A : BinaryFractionalWalkOracle.Adjacency 4 :=
    #v[#v[true,true,false,false],#v[false,true,true,false],#v[false,false,false,false],#v[false,false,false,true]]
  unless reachablePairs A == [(0,1),(0,2),(1,2)] do
    throw (IO.userError "the search domain lost a reachable demand or kept a loop or unreachable pair")
  IO.eprintln "PASS factor search keeps the direct and transitive demand pairs and omits equal or disconnected endpoints"
  let empty : BinaryFractionalWalkOracle.Adjacency 0 := #v[]
  unless (reachablePairs empty).isEmpty do
    throw (IO.userError "the empty graph produced a demand")
  IO.eprintln "PASS the empty graph has no retained demand pairs"
