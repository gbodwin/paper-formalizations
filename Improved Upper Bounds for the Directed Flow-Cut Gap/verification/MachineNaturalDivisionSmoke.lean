import DirectedFlowCutGap.MachineNaturalDivision

open DirectedFlowCutGap
open BinaryArithmetic (Bits value)

private def padded (n zeros : ℕ) : Bits := n.bits ++ List.replicate zeros false

def main : IO Unit := do
  for (numerator,divisor,q,r) in [(padded 37 3,padded 5 2,7,2),(padded 2 2,padded 7 1,0,2),
      (padded 6 2,padded 0 5,0,6)] do
    let reached := MachineNaturalDivision.divide numerator divisor
    let expected := BinaryDivision.divide numerator divisor
    let width := numerator.length+divisor.length
    unless reached.quotient == expected.quotient && reached.remainder == expected.remainder &&
        value reached.quotient == q && value reached.remainder == r && reached.steps ≤ MachineNaturalDivision.budget width do
      throw (IO.userError "addressed division did not preserve the quotient, remainder, or work bound")
    IO.println s!"PASS padded addressed division at {value numerator}/{value divisor} returns {q} remainder {r}, charge {reached.steps}"
