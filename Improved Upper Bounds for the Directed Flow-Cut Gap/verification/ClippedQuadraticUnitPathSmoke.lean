import DirectedFlowCutGap.RationalQuadraticCorridorGuard

open scoped BigOperators NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (weightQ originalTotal)
open RationalTunableEdgeFamily (processed)
open RationalQuadraticCorridorGuard

private def chain : Adjacency 62 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def encodeWeight (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def weights : Weights 62 :=
  let larger := encodeWeight (3/125)
  let regular := encodeWeight (61/3750)
  Vector.ofFn fun s => Vector.replicate 62 (if s.val = 0 then larger else regular)

def main : IO Unit := do
  let W := originalTotal chain weights
  let kept := keptArcs chain weights 1
  unless decide (W = 1) && kept.card == 61 do
    throw (IO.userError "the unit-budget chain must keep all 61 light arcs")
  let q := weightQ (processed 80 weights)
  unless decide (W < ∑ e ∈ kept, q e) &&
      !quadraticTest kept q W 1 && clippedQuadraticTest kept q W 1 do
    throw (IO.userError "clipping must admit positive excess rejected at the largest threshold")
  unless !clippedQuadraticTest kept (weightQ (processed 1 weights)) W 1 do
    throw (IO.userError "the clipped test must still reject the larger excess at multiplier one")
  IO.println "PASS clipping admits the full 61-arc unit-budget corridor rejected by the largest-weight guard"
