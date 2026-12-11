import DirectedFlowCutGap.RationalDisjointResidualInventories

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalCertifiedResidualUniform (certifiedPaid residualBound)
open RationalResidualComponentHorizon (labels componentSize)
open RationalDisjointResidualInventories (blockCandidates familyCount cuts)
open RationalExactEdgeOracle (checkDemandCut)
open RationalShortUniformSearch (loss)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def separated : Adjacency 12 := Vector.ofFn fun s => Vector.ofFn fun t =>
  decide (s.val + 1 = t.val ∧ s.val ≠ 5)

private def separatedWeights : Weights 12 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if separated[s.val][t.val] then word (1/5) else zero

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
  let classes := labels separated separatedWeights
  let a := blockCandidates separated separatedWeights classes[0]
  let b := blockCandidates separated separatedWeights classes[6]
  unless classes[0] != classes[6] && (residualBound separated separatedWeights).card == 10 &&
      componentSize separated separatedWeights == 5 && a.length == 31 && b.length == 31 &&
      familyCount separated separatedWeights == 2*31^6+10 do
    throw (IO.userError "the two chains must have separate 31-cut inventories and an additive fixed-length family count")
  IO.println "PASS two disjoint chains give 31 valid candidate cuts per active component and additive count 2 * 31^6 + 10"
  let selected := cuts chain chainWeights
  let ratio := loss chain chainWeights selected
  unless selected.length == 4 && ratio == 3/2 && selected.all (checkDemandCut chain (demands chain chainWeights)) do
    throw (IO.userError s!"the chain must give four aligned slots with optimum ratio 3/2, got {selected.length} and {(ratio : ℚ)}")
  IO.println "PASS the nonempty chain optimizer produces four original-demand cuts at exact ratio 3/2"
  let paid := certifiedPaid mixed mixedWeights
  unless componentSize mixed mixedWeights == 0 && cuts mixed mixedWeights == [paid] &&
      paid == {(0,1)} && checkDemandCut mixed (demands mixed mixedWeights) paid do
    throw (IO.userError "the zero-coordinate alignment must retain the original paid singleton")
  IO.println "PASS the empty residual inventory aligns to the single certified paid original cut"
