import DirectedFlowCutGap.RationalInstanceEdgeFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩

private def weights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if cycle[s.val][t.val] then half else BinaryRational.zero

def main : IO Unit := do
  let reached := RationalInstanceEdgeFactor.leastSupportedWithBinaryWork cycle weights
  let reference := RationalInstanceEdgeFactor.leastSupportedWithCalls cycle weights
  unless reached.1 == 2 && reference == (reached.1,reached.2.1) && reached.2.2 > 0 &&
      decide (reached.2.2 ≤ RationalInstanceEdgeFactor.binaryEliminationBudget cycle weights 2) do
    throw (IO.userError "the exact binary instance factor, trial count, or recorded work disagrees")
  IO.println s!"PASS binary elimination preserves exact factor two and {reached.2.1} trials, charged {reached.2.2} scalar binary steps"
