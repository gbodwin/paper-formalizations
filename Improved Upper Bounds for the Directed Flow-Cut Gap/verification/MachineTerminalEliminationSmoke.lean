import DirectedFlowCutGap.MachineTerminalElimination

open DirectedFlowCutGap
open MeasuredRationalRows (Row)

private def row (coefficient constant : ℚ) : Row 1 :=
  (MeasuredRationalRows.encode ⟨fun _ => coefficient,constant⟩).1

def main : IO Unit := do
  let negativeZero : MeasuredSignedRational.SignedFraction := ⟨true,BinaryRational.zero⟩
  let left := (MeasuredSignedRational.encode (-1/2 : ℚ)).1
  let right := (MeasuredSignedRational.encode (-1/3 : ℚ)).1
  let down := MachineSignedRationalCompare.less left right
  let up := MachineSignedRationalCompare.less right left
  unless down.1 && !up.1 && !(MachineSignedRationalCompare.isNegative negativeZero).1 do
    throw (IO.userError "addressed signed comparison returned a wrong sign or order")
  IO.println "PASS addressed signed comparison orders -1/2 below -1/3 and treats signed zero as zero"

  let zeros : List (Row 0) := [⟨#v[],negativeZero⟩]
  let negative : List (Row 0) := [⟨#v[],left⟩]
  let zeroResult := MachineTerminalElimination.infeasible 0 zeros
  let negativeResult := MachineTerminalElimination.infeasible 0 negative
  unless !zeroResult.1 && negativeResult.1 && zeroResult.2 > 0 && negativeResult.2 > 0 do
    throw (IO.userError "addressed terminal check mishandled a stored constant")
  IO.println s!"PASS addressed terminal reads accept signed zero and reject a negative constant, charges {zeroResult.2}/{negativeResult.2}"

  let inconsistent := [row 1 0,row (-1) (-1)]
  let consistent := [row 1 2,row (-1) (-1)]
  let reject := MachineTerminalElimination.infeasible 1 inconsistent
  let accept := MachineTerminalElimination.infeasible 1 consistent
  unless reject.1 && !accept.1 && reject.1 == (MeasuredBinaryElimination.infeasible 1 inconsistent).1 &&
      accept.1 == (MeasuredBinaryElimination.infeasible 1 consistent).1 do
    throw (IO.userError "addressed terminal decision disagreed after projecting a coordinate")
  IO.println s!"PASS the addressed terminal keeps both exact decisions after projection, charges {reject.2}/{accept.2}"
