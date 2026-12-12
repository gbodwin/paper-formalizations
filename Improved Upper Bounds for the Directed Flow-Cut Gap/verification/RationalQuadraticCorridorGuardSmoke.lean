import DirectedFlowCutGap.RationalQuadraticCorridorGuard

open scoped NNRat
open DirectedFlowCutGap
open RationalQuadraticCorridorGuard
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open BinaryRational (Fraction zero)

private def path : Adjacency 3 :=
  #v[#v[false,true,false], #v[false,false,true], #v[false,false,false]]

private def cheap : Fraction := ⟨[true],[false,false,false,false,true,false,true],by decide⟩

private def expensive : Fraction := ⟨[true,true,true,true,false,false,true],
  [false,false,false,false,true,false,true],by decide⟩

private def weights : Weights 3 :=
  #v[#v[zero,cheap,zero], #v[zero,zero,expensive], #v[zero,zero,zero]]

def main : IO Unit := do
  let light := lightAdjacency path weights 1
  unless decide (RationalEdgeDecomposition.originalTotal path weights = 1) &&
      (RationalEdgeThresholds.demands path weights).contains (0,2) &&
      light[0][1] && !light[1][2] do
    throw (IO.userError "the originally reachable threshold pair must cross a paid arc")
  let kept := keptArcs path weights 1
  unless kept.card == 0 && guard path weights 1 1 do
    throw (IO.userError "the paid arc should disconnect the original threshold demand")
  let prepared := (Finset.univ : Finset (Fin 100))
  unless quadraticTest prepared (fun _ => 101 / 10000) 1 1 do
    throw (IO.userError "capped mass should cover this positive excess")
  if quadraticTest prepared (fun _ => 102 / 10000) 1 1 then
    throw (IO.userError "capped mass should decline this larger positive excess")
  IO.println "PASS rational corridor guard checks paid removal and both quadratic outcomes"
