import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap EdgeFactorOrientation
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeFactorRegions (Edge)

private def adjacency {n : ℕ} (support : List (Edge n)) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide ((u,v) ∈ support)

def main : IO Unit := do
  let fork : Adjacency 3 := adjacency [(0,1),(0,2)]
  let reversed := transpose fork
  unless !preferred fork && preferred reversed && transpose reversed == fork &&
      preferred (EdgeFactorDegreeOrder.relabel (Equiv.swap 0 2) reversed) do
    throw (IO.userError "the orientation filter mishandled a fork or its relabeling")
  IO.println "PASS orientation filtering preserves the reversed fork under relabeling and skips the forward fork"
  let cycle : Adjacency 3 := adjacency [(0,1),(1,2),(2,0)]
  unless preferred cycle && preferred (transpose cycle) do
    throw (IO.userError "the orientation filter removed a tied representative")
  IO.println "PASS the orientation filter retains both directions when their degree moments tie"
  let ordered := (EdgeFactorOrderedGeneration.edgeLists 3).map adjacency
  let retained := ordered.filter preferred
  unless 0 < retained.length && retained.length < ordered.length do
    throw (IO.userError "orientation filtering removed none or all of the degree-ordered candidates")
  IO.println s!"PASS orientation filtering retains {retained.length} of {ordered.length} degree-ordered candidates on three vertices"
