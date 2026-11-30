import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap RationalEdgeFactorRegions
open scoped NNRat

def main : IO Unit := do
  let A : BinaryFractionalWalkOracle.Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let P : List (Edge 2) := [(0,1)]
  let coordinates := activeCoordinates A P
  let system := RationalCoordinateProjection.project coordinates (rows A 1 P)
  unless coordinates.size == 3 && system.length < (rows A 1 P).length do
    throw (IO.userError "the active region retained missing arcs or unused potentials")
  let feasible := activeCandidates A 1 P
  unless !feasible.isEmpty && feasible.all (fun x =>
      length x (0,1) == 1 && length x (1,0) == 0 &&
        potential x (0,1) 0 == 0 && potential x (0,1) 1 == 1 &&
        potential x (1,0) 0 == 0) do
    throw (IO.userError "the projection changed the single-arc threshold witness")
  IO.eprintln s!"PASS single-arc region retains three of {Space 2} coordinates and checks all {feasible.length} candidate witnesses"
  let empty : BinaryFractionalWalkOracle.Adjacency 1 := #v[#v[false]]
  unless (activeCoordinates empty []).size == 0 &&
      !(activeCandidates empty 0 []).isEmpty &&
      (activeCandidates empty 1 [(0,0)]).isEmpty do
    throw (IO.userError "zero-coordinate feasibility or the contradictory self-demand changed")
  IO.eprintln "PASS the zero-coordinate empty region stays feasible and the self-demand region stays infeasible"
