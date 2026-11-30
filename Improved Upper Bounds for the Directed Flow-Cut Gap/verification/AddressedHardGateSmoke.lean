import DirectedFlowCutGap.AddressedHardGateRange

open DirectedFlowCutGap BinaryIntegerCutoff

def main : IO Unit := do
  let first := (2 : ℕ)^86
  let prior := compute (first-1) (first-1)
  let tooLow := compute first (first-1)
  let atMinimum := compute first first
  let tooHigh := compute first (first+1)
  unless prior.inside && !prior.hard && tooLow.inside && !tooLow.hard &&
      atMinimum.inside && atMinimum.hard && !tooHigh.inside && !tooHigh.hard do
    throw (IO.userError "the numerical cutoff changed at the first possible dimension")
  IO.println "PASS the numerical hard gate is off below 2^86 vertices and turns on at level 2^86 in that dimension"
