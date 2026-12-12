import DirectedFlowCutGap.MeasuredCorridorProposal

open scoped NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredCorridorProposal (checkOn prepare)

private def arc : Adjacency 2 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def lengths : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)

def main : IO Unit := do
  let pairs := prepare arc lengths
  let c : Edge 2 → ℚ≥0 := fun _ => 1
  let invalid : List (Edge 2) := [(0,1),(1,0)]
  let mask := (MeasuredGroupedCutMask.mask invalid).1
  let closure := MeasuredDirectDemandClosure.packedChecks arc pairs.1 mask
  let price := MeasuredCorridorProposalPrice.check (RationalEdgeDecomposition.originalWeight arc lengths) c 2 mask
  let observed := checkOn arc lengths pairs.1 2 c invalid
  unless closure.1 && price.1 && !observed.1 do
    throw (IO.userError "the affordable cut with a nonarc must fail only its incidence check")
  let repeated := checkOn arc lengths pairs.1 1 c [(0,1),(0,1)]
  unless repeated.1 do
    throw (IO.userError "a repeated arc must be priced once")
  IO.println "PASS a price-feasible separating nonarc fails incidence alone and repeated arcs count once"
