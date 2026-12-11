import DirectedFlowCutGap.RationalDisjointResidualInventories

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalResidualComponentHorizon (labels)
open RationalDisjointResidualInventories (cutsByCachedCounts cutsByMeasuredCounts)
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
  let cached := cutsByCachedCounts chain chainWeights
  let repeated := cutsByMeasuredCounts chain chainWeights
  let ratio := loss chain chainWeights cached.1
  unless cached.1 == repeated.1 && cached.1.length == 4 && ratio == 3/2 &&
      cached.1.all (checkDemandCut chain (demands chain chainWeights)) && cached.2 < repeated.2 do
    throw (IO.userError "the cached keys must preserve the exact ordered cuts and reduce the measured fee")
  IO.println s!"PASS cached keys keep the exact four ordered original cuts at ratio 3/2 and reduce binary key work from {repeated.2} to {cached.2}"
  let solo := cutsByCachedCounts mixed mixedWeights
  unless solo.1 == [{(0,1)}] && solo == cutsByMeasuredCounts mixed mixedWeights do
    throw (IO.userError "zero-coordinate cached keys must preserve the certified paid cut and fee")
  IO.println s!"PASS cached zero-coordinate search emits the certified singleton at {solo.2} recorded units"
