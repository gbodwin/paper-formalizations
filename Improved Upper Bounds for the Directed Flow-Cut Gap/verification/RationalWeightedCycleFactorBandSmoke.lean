import DirectedFlowCutGap.RationalWeightedCycleFactorBand

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let cycle : Adjacency 5 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let values : Vector Fraction 5 := #v[word (1/3), word (7/20), word (2/5), word (1/3), word (1/3)]
  let lengths : Weights 5 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if cycle[s.val][t.val] then values[s.val] else zero
  let source := MeasuredRescaleWire.encode cycle lengths
  let chosen := RationalWeightedCycleFactorBand.evaluateSource source
  unless chosen == some 2 do
    throw (IO.userError "the unequal-weight cyclic band did not certify factor 2")
  IO.println "PASS an unequal-weight 5-cycle certifies its exact factor 2 from literal input"

  let outside : Weights 5 := lengths.set 1 ((lengths.get 1).set 2 (word (1/6)))
  let outsideSource := MeasuredRescaleWire.encode cycle outside
  unless (RationalWeightedCycleFactorBand.evaluateSource outsideSource).isNone do
    throw (IO.userError "a weight below the certified hop band was accepted")
  IO.println "PASS an arc outside the threshold band refuses the exact shortcut"
