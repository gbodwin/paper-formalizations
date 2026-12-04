import DirectedFlowCutGap.RationalDemandPathCorridor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalDemandPathCorridor (corridor thresholdCorridor)

private def split : Adjacency 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u.val ≥ 2 && v.val ≥ 2 && u != v)

private def splitWeights : Weights 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  if u == 0 && v == 1 then BinaryRational.one
  else if split[u.val][v.val] then ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  else BinaryRational.zero

private def detour : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u == 1 && (v == 2 || v == 3)) || (u == 2 && v == 1)

def main : IO Unit := do
  unless decide (thresholdCorridor split splitWeights = {(0,1)}) do
    throw (IO.userError "the 42 positive arcs in the separate complete component should leave the corridor")
  IO.println "PASS the original threshold corridor keeps the isolated unit arc and drops all 42 positive arcs in the complete component"
  unless decide (corridor detour [(0,3)] = {(0,1),(1,2),(2,1),(1,3)} ∧
      corridor detour [(3,0)] = ∅ ∧ corridor detour [] = ∅) do
    throw (IO.userError "the corridor should include walk detours but exclude unreachable and empty demands")
  IO.println "PASS a walk-only detour is retained, and unreachable or empty demand lists give empty corridors"
