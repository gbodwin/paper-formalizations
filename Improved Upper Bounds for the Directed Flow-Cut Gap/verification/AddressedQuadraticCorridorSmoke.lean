import DirectedFlowCutGap.AddressedQuadraticCorridor

open scoped NNRat
open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def fraction (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def chain : Adjacency 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def original : Weights 3 :=
  Vector.replicate 3 (Vector.replicate 3 (fraction (1/2)))

def main : IO Unit := do
  let demand := AddressedCorridorDistanceFlags.demand chain original
  let reach := AddressedCorridorDistanceFlags.reach chain original
  unless demand.1[0][2] && demand.1[2][0] && !demand.1[0][1] &&
      reach.1[0][2] && !reach.1[2][0] && reach.1[2][2] do
    throw (IO.userError "stored flags must distinguish the threshold and reachability")
  let zero := AddressedQuadraticCorridor.build chain original []
  let paid := AddressedQuadraticCorridor.build chain original [true]
  let refused := AddressedQuadraticCorridor.search chain original [true,true] (fraction 1)
    [true] [false,true]
  unless decide (zero.1 = chain) &&
      decide (paid.1 = Vector.replicate 3 (Vector.replicate 3 false)) && !refused.1 do
    throw (IO.userError "the actual corridor must retain the unpaid path and omit all paid arcs")
  let limit := AddressedQuadraticCorridor.preparationBudget 3 3
  unless decide (zero.2 ≤ limit) && decide (paid.2 ≤ limit) &&
      decide (refused.2 ≤ AddressedQuadraticCorridor.searchBudget 3 3) do
    throw (IO.userError "the prepared corridor or its search exceeded the component budget")
  IO.println "PASS charged quadratic corridor builds exact flags and preserves its support-search allowance"
