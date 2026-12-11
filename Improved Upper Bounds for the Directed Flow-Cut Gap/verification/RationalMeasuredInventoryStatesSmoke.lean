import DirectedFlowCutGap.RationalDisjointResidualInventories

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalResidualComponentHorizon (labels)
open RationalDisjointResidualInventories (cutsByCounts cutsByMeasuredCounts)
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
  let result := cutsByMeasuredCounts chain chainWeights
  let ratio := loss chain chainWeights result.1
  unless result.1.length == 4 && ratio == 3/2 &&
      ratio == loss chain chainWeights (cutsByCounts chain chainWeights) &&
      result.1.all (checkDemandCut chain (demands chain chainWeights)) && result.2 > 0 do
    throw (IO.userError "measured residual counts failed the original-demand comparison")
  IO.println s!"PASS four original-demand cuts keep exact ratio 3/2 with {result.2} recorded binary key units"
  let solo := cutsByMeasuredCounts mixed mixedWeights
  unless solo.1 == [{(0,1)}] do
    throw (IO.userError "the measured optimizer must keep the certified paid singleton")
  IO.println s!"PASS zero-coordinate compression emits the certified singleton at {solo.2} recorded units"
  let present (cut : Nat) (i : Fin 3) := decide (cut = i.val)
  let first := (MeasuredInventorySignature.keys present [0,1,1,2,1,2,0]).1
  let permuted := (MeasuredInventorySignature.keys present [1,0,2,1,0,2,1]).1
  let shorter := (MeasuredInventorySignature.keys present [0,1,1,2,1,2]).1
  unless first.map BinaryArithmetic.value == #v[2,3,2] &&
      (MeasuredInventorySignature.equalKeys first permuted).1 &&
      !(MeasuredInventorySignature.equalKeys first shorter).1 do
    throw (IO.userError "binary marginal count comparison failed")
  IO.println "PASS canonical binary keys compare equal after reordering and detect a missing occurrence"
