import DirectedFlowCutGap.BinarySolverSetupWork

open DirectedFlowCutGap BinarySolverOuterControls

private def check (n κ : ℕ) (useLine : Bool) : IO Unit := do
  let actual := if useLine then edgeWithMachineArithmetic n κ else vertexWithMachineArithmetic n κ
  let width := n.size+κ.size
  let exponent := max 1 n.size*κ
  unless actual.extra == exponent && actual.confidence == exponent+1 &&
      actual.paid > 0 && actual.paid ≤ BinarySolverSetupWork.widthBudget width do
    throw (IO.userError "setup work or output exceeded the exact binary-width statement")
  IO.println s!"PASS scalar setup line={useLine} binary width={width} samples={actual.confidence}"

def main : IO Unit := do
  check 0 0 false
  check 3 (2^24+3) false
  check 3 (2^24+3) true
