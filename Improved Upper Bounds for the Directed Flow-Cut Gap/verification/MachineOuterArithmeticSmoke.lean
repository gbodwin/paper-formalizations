import DirectedFlowCutGap.BinarySolverOuterControls

open DirectedFlowCutGap BinarySolverOuterControls

private def check (useLine : Bool) (n κ extra trials : ℕ) : IO Unit := do
  let prior := if useLine then edgeWithMachineDraws n κ else vertexWithMachineDraws n κ
  let actual := if useLine then edgeWithMachineArithmetic n κ else vertexWithMachineArithmetic n κ
  unless actual.draws == prior.draws && actual.extra == extra && actual.extra == prior.extra &&
      actual.confidence == trials && actual.confidence == prior.confidence &&
      actual.paid > 0 && actual.paid ≤ prior.paid+machineArithmeticExtra n κ do
    throw (IO.userError "the addressed controls changed the draw, confidence, repetitions, or work bound")
  IO.println s!"PASS addressed controls line={useLine} dimension={n} exponent={extra} samples={trials}"

def main : IO Unit := do
  check false 0 1 1 2
  check false 3 2 4 5
  check true 3 2 4 5
