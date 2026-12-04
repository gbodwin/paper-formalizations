import DirectedFlowCutGap.RationalDemandLightFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def A : Adjacency 4 :=
  #v[#v[true,true,false,false], #v[false,true,true,false],
     #v[false,false,true,true], #v[true,true,false,true]]

private def tiny : BinaryRational.Fraction :=
  ⟨[true], [false,true,false,false,false,true], by decide⟩

private def w : Weights 4 :=
  let z := BinaryRational.zero
  let unit := BinaryRational.one
  #v[#v[unit,tiny,z,z], #v[z,unit,unit,z], #v[z,z,tiny,unit], #v[tiny,tiny,z,tiny]]

def main : IO Unit := do
  let W := RationalEdgeDecomposition.originalTotal A w
  let factor := RationalUniversalEdgeFactor.compute 4 W
  unless factor == 2 do
    throw (IO.userError "expected exact factor two for the four-vertex graph")
  unless decide ((1/4 : ℚ≥0) < RationalOriginalEdgeFamily.lightMass A w factor 4) do
    throw (IO.userError "expected the large-light-mass branch")
  if RationalWeightedLightBudget.accepts A w 4 factor then
    throw (IO.userError "the weighted walk bound should refuse the graph")
  IO.println "PASS the weighted walk bound refuses this large-light-mass graph"
  let some cuts := RationalDemandLightFamily.tryDirectCuts A w 4 factor |
    throw (IO.userError "adjusted distances should preserve every demanded pair")
  unless 0 < cuts.length && cuts.all (checkDemandCut A (demands A w)) do
    throw (IO.userError "every returned cut must meet the original demands")
  IO.println s!"PASS comparing adjusted distances emits {cuts.length} valid original cuts"
