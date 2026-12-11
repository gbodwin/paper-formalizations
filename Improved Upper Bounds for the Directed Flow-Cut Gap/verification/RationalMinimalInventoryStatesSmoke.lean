import DirectedFlowCutGap.RationalDisjointResidualInventories

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalResidualComponentHorizon (labels)
open RationalDisjointResidualInventories (cutsByTrieCounts cutsByMinimalCounts blockCandidates blockMinimalCandidates)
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
  let owner := (labels chain chainWeights)[0]
  let full := blockCandidates chain chainWeights owner
  let minimal := blockMinimalCandidates chain chainWeights owner
  unless full.length == 7 && minimal.length == 3 && minimal.all (fun cut => cut.card == 1) do
    throw (IO.userError "the chain must keep exactly three singleton candidates")
  let reduced := cutsByMinimalCounts chain chainWeights
  let original := cutsByTrieCounts chain chainWeights
  let ratio := loss chain chainWeights reduced.1
  unless ratio == 3/2 && ratio == loss chain chainWeights original.1 &&
      reduced.1.length == 4 && reduced.1.all (checkDemandCut chain (demands chain chainWeights)) &&
      reduced.2 < original.2 do
    throw (IO.userError "removing dominated cuts changed the original cut guarantee or fee")
  IO.println s!"PASS the chain keeps 3 of 7 candidates and four valid original cuts at exact ratio 3/2, from {original.2} to {reduced.2} recorded key units"
  let solo := cutsByMinimalCounts mixed mixedWeights
  unless solo.1 == [{(0,1)}] do
    throw (IO.userError "dominated cuts must retain the certified paid singleton")
  IO.println s!"PASS minimal inventory retains the certified paid singleton at {solo.2} recorded key units"
