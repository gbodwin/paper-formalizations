import DirectedFlowCutGap.MeasuredFallbackBisectionConstruction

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
  let oracle (factor : Nat) := (decide (4 ≤ factor),7)
  let controlled := MeasuredFactorBisectionControl.search oracle 17
  let pureTrial := RationalInstanceEdgeFactor.bisectCounted oracle ((17 : Nat).log2+1) 1 17
  let terminal := MeasuredFactorBisectionControl.run oracle 3 4 4
  let exhausted := MeasuredFactorBisectionControl.run oracle 0 1 17
  unless controlled.factor == 4 && (controlled.factor,controlled.trials,controlled.trialWork) == pureTrial &&
      controlled.controlWork > 0 && controlled.controlWork ≤ MeasuredFactorBisectionControl.searchBudget 5 &&
      terminal.factor == 4 && terminal.trials == 0 && terminal.trialWork == 0 && terminal.controlWork > 0 &&
      exhausted.factor == 1 && exhausted.controlWork == 0 do
    throw (IO.userError "the binary controller changed a reachable midpoint or terminal result")
  IO.println s!"PASS binary fuel and midpoint control preserve {controlled.trials} trials and {controlled.trialWork} oracle units"

  let weights := cycleWeights (word (1/2))
  let controlled := MeasuredFallbackFactorSearch.runWithBinarySearch cycle weights
  let old := MeasuredFallbackFactorSearch.runWithIndexedCoordinates cycle weights
  unless controlled.factor == 2 && controlled.factor == old.factor && controlled.calls == 2 &&
      controlled.calls == old.calls && controlled.trialWork == old.trialWork && controlled.setup > old.setup do
    throw (IO.userError "the binary controller changed the typed factor search or trial ledger")
  IO.println s!"PASS two exact factor trials add {controlled.setup-old.setup} control units and preserve trial work"

  let below := cycleWeights (word (1/4))
  let skipped := MeasuredFallbackFactorSearch.runWithBinarySearch cycle below
  let before := MeasuredFallbackFactorSearch.runWithIndexedCoordinates cycle below
  unless skipped.factor == 0 && skipped.factor == before.factor && skipped.calls == 0 &&
      skipped.trialWork == 0 && skipped.setup == before.setup do
    throw (IO.userError "the demand-free branch reached separable bisection control")
  IO.println "PASS the demand-free branch reaches no bisection control"

  let processed := MeasuredFallbackBisectionConstruction.processed graph graphWeights
  let old := MeasuredFallbackIndexedConstruction.processed graph graphWeights
  unless processed.cuts == old.cuts && processed.cuts.length == 31 && processed.factorSetup > old.factorSetup &&
      processed.trialWork == old.trialWork && processed.historyWork == old.historyWork do
    throw (IO.userError "the processed history changed with measured control")
  IO.println s!"PASS processed history preserves 31 cuts and adds {processed.factorSetup-old.factorSetup} control units"
