import DirectedFlowCutGap.AddressedQuadraticLightGraph

open scoped NNRat
open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def fraction (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def chain : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def original : Weights 4 :=
  Vector.replicate 4 (Vector.ofFn fun t => fraction (if t.val = 1 then 1/80 else
    if t.val = 2 then 1/40 else 1/20))

def main : IO Unit := do
  let factorOne : Bits := [true,false]
  let result := AddressedQuadraticLightGraph.build chain original factorOne
  let zeroFactor := AddressedQuadraticLightGraph.build chain original []
  unless result.1[0][1] && !result.1[1][2] && !result.1[2][3] && !result.1[3][0] &&
      decide (zeroFactor.1 = chain) do
    throw (IO.userError "the light graph must exclude equality, heavy arcs, and nonarcs")
  let limit := AddressedQuadraticLightGraph.budget 4 7
  unless decide (result.2 ≤ limit) && decide (zeroFactor.2 ≤ limit) do
    throw (IO.userError "the light graph exceeded its charge")
  IO.println "PASS charged binary light graph respects exact paid thresholds and skips nonarcs"
