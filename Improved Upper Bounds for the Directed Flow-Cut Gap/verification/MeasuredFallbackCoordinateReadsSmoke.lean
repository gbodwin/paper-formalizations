import DirectedFlowCutGap.MeasuredFallbackIndexedConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def cycleWeights (q : Fraction) : Weights 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then q else zero

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def graphWeights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let weights := cycleWeights (word (1/2))
  let support := MeasuredFallbackCheckedSupport.buildWithFlags cycle weights
  let coords := MeasuredFallbackCoordinates.build cycle weights support.2
    (MeasuredFallbackCheckedSupport.flags_value cycle weights)
  let one := MeasuredFallbackCoordinateReads.build cycle weights coords.1 [] 2
  let indexed := MeasuredFallbackFactorSearch.runWithIndexedCoordinates cycle weights
  let earlier := MeasuredFallbackFactorSearch.runWithCoordinates cycle weights
  unless indexed.factor == 2 && indexed.factor == earlier.factor && indexed.calls == 2 &&
      indexed.calls == earlier.calls && indexed.setup == earlier.setup &&
      indexed.trialWork == earlier.trialWork+indexed.calls*one.coordinateWork && one.coordinateWork > 0 do
    throw (IO.userError "the checked coordinate reads changed a decision or fee beyond their ledger")
  IO.println s!"PASS two factor trials preserve {earlier.trialWork} arithmetic units and add {one.coordinateWork} checked coordinate units per trial"

  let below := cycleWeights (word (1/4))
  let skipped := MeasuredFallbackFactorSearch.runWithIndexedCoordinates cycle below
  let before := MeasuredFallbackFactorSearch.runWithCoordinates cycle below
  unless skipped.factor == 0 && skipped.factor == before.factor && skipped.calls == 0 &&
      skipped.trialWork == 0 && skipped.setup == before.setup do
    throw (IO.userError "the demand-free case reached a trial")
  IO.println "PASS empty threshold demands reach no trial or trial coordinate work"

  let processed := MeasuredFallbackIndexedConstruction.processed graph graphWeights
  let old := MeasuredFallbackCoordinateConstruction.processed graph graphWeights
  unless processed.cuts == old.cuts && processed.cuts.length == 31 && processed.factorSetup == old.factorSetup &&
      processed.trialWork > old.trialWork && processed.historyWork == old.historyWork do
    throw (IO.userError "the processed history or its inherited costs changed")
  IO.println s!"PASS processed history preserves 31 cuts and adds {processed.trialWork-old.trialWork} trial coordinate units"
