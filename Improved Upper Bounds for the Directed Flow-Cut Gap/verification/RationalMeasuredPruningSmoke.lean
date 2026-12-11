import DirectedFlowCutGap.RationalDisjointResidualInventories

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalResidualComponentHorizon (labels)
open RationalDisjointResidualInventories (cutsByMinimalCounts cutsWithMeasuredPruning blockCandidates blockMeasuredMinimalCandidates)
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
  let measured := blockMeasuredMinimalCandidates chain chainWeights owner
  unless full.length == 7 && measured.1.length == 3 && measured.1.all (fun cut => cut.card == 1) do
    throw (IO.userError "measured pruning must keep three of seven original cuts")
  let pruned := cutsWithMeasuredPruning chain chainWeights
  let expected := cutsByMinimalCounts chain chainWeights
  let ratio := loss chain chainWeights pruned.1
  unless (pruned.1,pruned.2.2) == expected && pruned.1.length == 4 &&
      ratio == 3/2 && pruned.1.all (checkDemandCut chain (demands chain chainWeights)) do
    throw (IO.userError "the pruning ledger changed an exact cut or its key ledger")
  IO.println s!"PASS three of seven candidates retain the exact four original cuts at ratio 3/2, {pruned.2.1} pruning units and {pruned.2.2} key units"
  let singleton := cutsWithMeasuredPruning mixed mixedWeights
  unless singleton.1 == [{(0,1)}] do
    throw (IO.userError "the paid singleton was changed")
  IO.println s!"PASS certified singleton uses {singleton.2.1} pruning units and {singleton.2.2} key units"
