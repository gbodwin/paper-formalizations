import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)

def main : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let demand := ([(0,1)] : List (Fin 2 × Fin 2))
  unless (RationalEdgeFactorRegions.boundedActiveCandidates graph 0 demand).isEmpty &&
      RationalUniversalEdgeFactor.streamedActiveRegionMax 1 graph 0 demand == 0 do
    throw (IO.userError "an infeasible required positive length was treated as a feasible region")
  IO.println "PASS mandatory threshold demand with zero budget is infeasible"
  unless RationalUniversalEdgeFactor.streamedActiveRegionMax 1 graph 1 demand == 1 &&
      RationalUniversalEdgeFactor.streamedActiveRegionMax 0 graph 1 demand == 0 do
    throw (IO.userError "the feasible region returned the wrong candidate or ignored the zero ceiling")
  IO.println "PASS the cached feasible base retains the threshold-one candidate and the zero ceiling"
