import DirectedFlowCutGap.RationalDisjointResidualInventories

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalResidualComponentHorizon (labels)
open RationalDisjointResidualInventories (cutsByCachedCounts cutsByTrieCounts)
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
  let trie := cutsByTrieCounts chain chainWeights
  let scan := cutsByCachedCounts chain chainWeights
  let ratio := loss chain chainWeights trie.1
  unless trie.1 == scan.1 && trie.1.length == 4 && ratio == 3/2 &&
      trie.1.all (checkDemandCut chain (demands chain chainWeights)) && trie.2 < scan.2 do
    throw (IO.userError "the trie must preserve the ordered cuts and reduce the recorded key fee")
  IO.println s!"PASS binary trie retains the exact four ordered original cuts at ratio 3/2 and changes key work from {scan.2} to {trie.2}"
  let solo := cutsByTrieCounts mixed mixedWeights
  unless solo.1 == [{(0,1)}] do
    throw (IO.userError "zero-coordinate trie must preserve the certified paid singleton")
  IO.println s!"PASS binary trie emits the certified paid singleton at {solo.2} recorded units"
