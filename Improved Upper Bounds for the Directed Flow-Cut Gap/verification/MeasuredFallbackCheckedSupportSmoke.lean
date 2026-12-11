import DirectedFlowCutGap.MeasuredFallbackCheckedConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open BinaryArithmetic (value)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def loopGraph : Adjacency 3 := #v[#v[false,true,false],#v[false,true,false],#v[false,false,true]]
private def loopWeights : Weights 3 := #v[#v[zero,one,zero],#v[zero,one,zero],#v[one,zero,one]]

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def cycleWeights (q : Fraction) : Weights 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then q else zero

private def processedGraph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def processedWeights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let scanned := MeasuredFallbackCheckedSupport.build loopGraph loopWeights
  let cap := MeasuredFallbackCheckedSupport.cap scanned
  unless value cap.1 == 1 && scanned.zero == (MeasuredFallbackSupport.build loopGraph loopWeights).zero &&
      decide ((1,1) ∉ scanned.zero ∧ (2,0) ∈ scanned.zero) && scanned.work > 0 && cap.2 > 0 do
    throw (IO.userError "checked support counted a positive loop or an absent arc")
  IO.println s!"PASS positive loops and absent weighted entries preserve endpoint cap one, charged {scanned.work}/{cap.2}"

  let w := cycleWeights (word (1/2))
  let actual := MeasuredFallbackFactorSearch.runChecked cycle w
  let expected := MeasuredFallbackFactorSearch.run cycle w
  unless actual.factor == 2 && actual.factor == expected.factor && actual.calls == 2 &&
      actual.calls == expected.calls && actual.trialWork == expected.trialWork && actual.trialWork > 0 &&
      actual.setup > expected.setup do
    throw (IO.userError "checked support changed the reached exact-factor trials")
  IO.println s!"PASS exact factor two after two trials, checked setup {actual.setup} and unchanged trial work {actual.trialWork}"

  let result := MeasuredFallbackCheckedConstruction.processed processedGraph processedWeights
  let old := MeasuredFallbackConstruction.processed processedGraph processedWeights
  unless result.cuts == old.cuts && result.cuts.length == 31 && result.factorSetup > old.factorSetup &&
      result.trialWork == old.trialWork && result.historyWork == old.historyWork do
    throw (IO.userError "sharing the checked processed support changed the history or trial work")
  IO.println s!"PASS shared processed support preserves 31 ordered cuts and all {result.trialWork} trial units"
