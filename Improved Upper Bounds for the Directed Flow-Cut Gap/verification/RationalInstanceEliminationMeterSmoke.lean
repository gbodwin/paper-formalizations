import DirectedFlowCutGap.RationalDerivedEdgeFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩

private def weights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if cycle[s.val][t.val] then half else BinaryRational.zero

def main : IO Unit := do
  let direct := RationalInstanceEdgeFactor.supportedMinimalCutsLocal cycle weights
  let reference := RationalInstanceEdgeFactor.supportedMinimalCuts cycle weights
  unless direct == reference && direct.length == 3 do
    throw (IO.userError "the single-arc restoration filter changed the ordered minimal cut list")
  IO.println s!"PASS single-arc restoration keeps the {direct.length} exact ordered minimal masks of the half-weight cycle"

  let reached := RationalInstanceEdgeFactor.leastSupportedWithEliminationWork cycle weights
  let previous := RationalInstanceEdgeFactor.leastSupportedWithCalls cycle weights
  unless reached.1 == 2 && previous == (reached.1,reached.2.1) &&
      reached.2.1 > 0 && reached.2.2 > 0 &&
      decide (reached.2.2 ≤ RationalInstanceEdgeFactor.eliminationBudget 3) do
    throw (IO.userError "the half-weight cycle did not reach the exact factor-two elimination")
  IO.println s!"PASS the half-weight cycle returns exact factor two after {reached.2.1} feasibility calls and {reached.2.2} recorded elimination units"
  let none : Adjacency 0 := #v[]
  let empty : Weights 0 := #v[]
  unless RationalInstanceEdgeFactor.leastSupportedWithEliminationWork none empty == (0,0,0) do
    throw (IO.userError "the empty graph should return without running elimination")
  IO.println "PASS the empty graph takes the zero-factor branch without any elimination"
