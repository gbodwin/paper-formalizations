import DirectedFlowCutGap.MachinePivotFactorSearch

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)

private def pair (a b : Edge 3) : Mask 3 :=
  (StoredCorridorCutMask.addEdge (StoredCorridorCutMask.addEdge (StoredCorridorCutMask.empty 3) a).1 b).1

def main : IO Unit := do
  let graph : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half : Fraction := ⟨[true,false],[false,true,false],by decide⟩
  let weights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then half else zero
  let edges : Vector (Edge 3) 3 := #v[(0,1),(1,2),(2,0)]
  let cuts := [pair (0,1) (1,2),pair (1,2) (2,0),pair (2,0) (0,1)]
  let one := [true,false,false]
  let two := [false,true,false]
  let first := MachinePivotFactorTrial.trial graph weights edges cuts one
  let second := MachinePivotFactorTrial.trial graph weights edges cuts two
  let oldFirst := MeasuredRawFactorTrial.decisionTrial graph weights edges cuts one
  let oldSecond := MeasuredRawFactorTrial.decisionTrial graph weights edges cuts two
  let allowance := MachinePivotFactorTrial.budget 3 3 3 + MeasuredFallbackCoordinateReads.budget 3 2
  unless first.1 == oldFirst.1 && second.1 == oldSecond.1 && first.1 != second.1 &&
      first.2 ≤ allowance && second.2 ≤ allowance do
    throw (IO.userError "addressed normalized projection changed the trial decision or exceeded its allowance")
  IO.println s!"PASS addressed normalized projection keeps both reference decisions on padded trial words, charges {first.2}/{second.2}"

  let some reached := MachinePivotFactorSearch.run graph weights edges cuts [true,true,false] |
    throw (IO.userError "normalized projection bisection did not return")
  let canonicalFirst := MachinePivotFactorTrial.trial graph weights edges cuts [true]
  let canonicalSecond := MachinePivotFactorTrial.trial graph weights edges cuts [false,true]
  unless reached.factor == 2 && reached.trials == 2 &&
      reached.trialWork == canonicalFirst.2+canonicalSecond.2 do
    throw (IO.userError "normalized projection bisection changed its expected count or canonical trial ledger")
  IO.println s!"PASS addressed projection bisection returns factor two in two trials, canonical trial charge {reached.trialWork}"
