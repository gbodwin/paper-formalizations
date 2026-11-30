import DirectedFlowCutGap.EdgeFactorDegreeOrder

open DirectedFlowCutGap EdgeFactorDegreeOrder
open BinaryFractionalWalkOracle (Adjacency)

def main : IO Unit := do
  let before : Adjacency 3 := #v[#v[false,true,false],#v[false,false,false],#v[true,true,false]]
  let expected : Adjacency 3 := #v[#v[false,false,false],#v[true,false,false],#v[true,true,false]]
  let after := relabel (Equiv.swap (0 : Fin 3) 1) before
  unless !degreeOrdered before && degreeOrdered after && after == expected do
    throw (IO.userError "degree-order filtering changed the directed relabeling")
  IO.println "PASS degree filtering rejects unsorted rows and accepts their exact relabeling"
  let empty : Adjacency 0 := #v[]
  unless degreeOrdered empty do
    throw (IO.userError "degree filtering rejected the empty graph")
  IO.println "PASS degree filtering accepts the empty graph"
