import DirectedFlowCutGap.RationalDisjointResidualInventories

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalResidualComponentHorizon (labels)
open RationalDisjointResidualInventories (blockStates cuts cutsByCounts)
open RationalExactEdgeOracle (checkDemandCut)
open RationalShortUniformSearch (loss)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def chain : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[false,false,false,true],#v[false,false,false,false]]

private def chainWeights : Weights 4 :=
  #v[#v[zero,word (1/3),zero,zero],#v[zero,zero,word (1/3),zero],
    #v[zero,zero,zero,word (1/3)],#v[zero,zero,zero,zero]]

private def mixed : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def mixedWeights : Weights 3 :=
  #v[#v[zero,word 1,zero],#v[zero,zero,word (1/4)],#v[zero,zero,zero]]

def main : IO Unit := do
  let label := (labels chain chainWeights)[0]
  let count := (blockStates chain chainWeights label 4).length
  let previous := cuts chain chainWeights
  let selected := cutsByCounts chain chainWeights
  let ratio := loss chain chainWeights selected
  unless count == 105 && selected.length == 4 && ratio == 3/2 && ratio == loss chain chainWeights previous &&
      selected.all (checkDemandCut chain (demands chain chainWeights)) do
    throw (IO.userError s!"expected 105 states, four slots and exact ratio 3/2, got {count}, {selected.length}, {(ratio : ℚ)}")
  IO.println "PASS 105 reachable marginal-count states replace 2401 ordered four-slot families and retain ratio 3/2"
  unless cutsByCounts mixed mixedWeights == [{(0,1)}] do
    throw (IO.userError "the zero-coordinate compressed family must give the original paid singleton")
  IO.println "PASS the zero-coordinate compressed family emits the same certified paid singleton"
