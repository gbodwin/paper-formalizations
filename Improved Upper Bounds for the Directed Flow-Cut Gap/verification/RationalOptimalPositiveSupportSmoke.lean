import DirectedFlowCutGap.RationalOptimalPositiveSupport

open scoped NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)

private def chain : Adjacency 42 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def weights : Weights 42 :=
  let q := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1/41))).1
  Vector.replicate 42 (Vector.replicate 42 q)

def main : IO Unit := do
  let W := originalTotal chain weights
  let a := RationalUniversalEdgeFactor.compute 42 W
  unless decide (W = 1) && a == 1 do
    throw (IO.userError "the chain must have unit budget and exact factor one")
  unless RationalAutomaticPositiveSupport.spanBound W a 82 == 0 &&
      RationalOptimalPositiveSupport.spanBound W a 81 == 40 &&
      RationalOptimalPositiveSupport.spanBound W a 82 == 41 do
    throw (IO.userError "the optimal span must reach the 41 arcs at multiplier 82")
  unless RationalOptimalPositiveSupport.check chain weights a 82 do
    throw (IO.userError "the optimized condition must certify the retained unit path")
  IO.println "PASS optimized positive-support check accepts a 41-arc unit-factor path"
