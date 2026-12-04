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

private def two : BinaryRational.Fraction := ⟨[false,true], [true], by decide⟩

private def w : Weights 4 :=
  let z := BinaryRational.zero
  #v[#v[two,tiny,z,z], #v[z,two,two,z], #v[z,z,tiny,two], #v[tiny,tiny,z,tiny]]

def main : IO Unit := do
  let W := RationalEdgeDecomposition.originalTotal A w
  let factor := RationalUniversalEdgeFactor.compute 4 W
  unless factor == 2 do
    throw (IO.userError "expected exact factor two for this four-vertex budget")
  unless decide ((1/4 : ℚ≥0) < RationalOriginalEdgeFamily.lightMass A w factor 4) do
    throw (IO.userError "expected the large-light-mass certificate branch")
  unless (List.range 5).all (fun j => !(RationalDemandLightLayerGuard.accepts A w 4 j factor)) do
    throw (IO.userError "the count-based guard should reject every admissible count at k=4")
  IO.println "PASS the count-based test rejects every admissible count at horizon scale four"
  let some cuts := RationalDemandLightFamily.tryWeightedCuts A w 4 factor |
    throw (IO.userError "the weighted test should accept this light-path budget")
  unless 0 < cuts.length && cuts.all (checkDemandCut A (demands A w)) do
    throw (IO.userError "the weighted cut list must meet the original demands")
  IO.println s!"PASS weighted loss accepts the large-light-mass graph at scale four and emits {cuts.length} valid original cuts"
