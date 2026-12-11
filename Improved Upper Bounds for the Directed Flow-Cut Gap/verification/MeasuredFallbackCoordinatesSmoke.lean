import DirectedFlowCutGap.MeasuredFallbackCoordinateConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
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
  let stored := MeasuredFallbackCoordinates.build cycle weights support.2
    (MeasuredFallbackCheckedSupport.flags_value cycle weights)
  unless stored.1.toList == List.ofFn (RationalInstanceEdgeFactor.supportCoordinates cycle weights) &&
      stored.1.toList == [(0,1),(1,2),(2,0)] && stored.2 > 0 do
    throw (IO.userError "the indexed support coordinates were changed or reordered")
  IO.println s!"PASS materialized all three ordered positive coordinates, work {stored.2}"

  let cached := MeasuredFallbackFactorSearch.runWithCoordinates cycle weights
  let reference := MeasuredFallbackFactorSearch.runChecked cycle weights
  unless cached.factor == 2 && cached.factor == reference.factor && cached.calls == 2 &&
      cached.calls == reference.calls && cached.trialWork == reference.trialWork &&
      cached.setup == reference.setup+stored.2 do
    throw (IO.userError "the cached query changed a reached trial or did not share the coordinate preparation")
  let below := cycleWeights (word (1/4))
  let skipped := MeasuredFallbackFactorSearch.runWithCoordinates cycle below
  let before := MeasuredFallbackFactorSearch.runChecked cycle below
  unless skipped.factor == 0 && skipped.factor == before.factor && skipped.calls == 0 &&
      skipped.trialWork == 0 && skipped.setup == before.setup do
    throw (IO.userError "the early no-demand branch allocated a coordinate vector")
  IO.println s!"PASS shared coordinates preserve two trials and {cached.trialWork} trial units, no-demand setup unchanged"

  let processed := MeasuredFallbackCoordinateConstruction.processed graph graphWeights
  let old := MeasuredFallbackCheckedConstruction.processed graph graphWeights
  unless processed.cuts == old.cuts && processed.cuts.length == 31 && processed.factorSetup > old.factorSetup &&
      processed.trialWork == old.trialWork && processed.historyWork == old.historyWork do
    throw (IO.userError "the processed construction did not preserve its inherited history and trial work")
  IO.println s!"PASS processed history preserves 31 cuts and {processed.trialWork} trial units"
