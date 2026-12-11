import DirectedFlowCutGap.WeakComponentExactFactor
import DirectedFlowCutGap.BinaryRawRational

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalInstanceEdgeFactor (leastSupported)
open WeakComponentExactFactor (leastByComponent)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def withTriangle : Adjacency 5 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    decide ((s.val,t.val) ∈ [(0,1),(1,2),(2,0),(3,4)])

private def withTriangleWeights : Weights 5 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val < 3 && withTriangle[s.val][t.val] then word (1/2)
    else if (s.val,t.val) = (3,4) then word 1 else zero

private def bridge : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1=t.val)

private def bridgeWeights : Weights 4 :=
  #v[#v[zero,word (3/5),zero,zero],#v[zero,zero,zero,zero],
    #v[zero,zero,zero,word (2/5)],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let joined := leastByComponent withTriangle withTriangleWeights
  unless joined == 2 && joined == leastSupported withTriangle withTriangleWeights do
    throw (IO.userError s!"the triangle and unit arc should have maximum exact factor two, got {joined}")
  IO.println "PASS disjoint directed triangle and unit arc reproduce the exact factor two"
  let connected := leastByComponent bridge bridgeWeights
  unless connected == 1 && connected == leastSupported bridge bridgeWeights do
    throw (IO.userError s!"the zero-weight bridge should preserve the exact factor one, got {connected}")
  IO.println "PASS a zero-weight bridge remains in its weak component and reproduces exact factor one"
  unless leastByComponent (#v[] : Adjacency 0) (#v[] : Weights 0) == 0 do
    throw (IO.userError "empty input should have exact factor zero")
  IO.println "PASS the empty graph has exact factor zero"
