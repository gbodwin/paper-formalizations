import DirectedFlowCutGap.MachineNormalizedPivotElimination

open DirectedFlowCutGap
open MeasuredRationalRows (Row)

private def field (q : ℚ) := (MeasuredSignedRational.encode q).1

def main : IO Unit := do
  let signedZero : MeasuredSignedRational.SignedFraction := ⟨true,⟨[false,false],[true,false],by decide⟩⟩
  let lower : Row 2 := ⟨#v[field 1,field 0],field 0⟩
  let allowed : Row 2 := ⟨#v[field (-1),field 0],field 2⟩
  let contradictory : Row 2 := ⟨#v[field (-1),field 0],field (-1)⟩
  let later : Row 2 := ⟨#v[signedZero,field 1],field 0⟩
  for (rows,expected) in [([lower,allowed,later],false),([lower,contradictory,later],true)] do
    let projected := MachinePivotElimination.projectWith MachineNormalizedPivotElimination.arithmetic rows
    let reached := MachineNormalizedPivotElimination.infeasible 2 rows
    let prior := MachineTerminalElimination.infeasible 2 rows
    unless projected.1.length == 2 && reached.1 == expected && reached.1 == prior.1 &&
        reached.2 ≤ MachineNormalizedPivotElimination.budget 2 rows.length 4 do
      throw (IO.userError "addressed pivot elimination changed the projected row count or decision")
    IO.println s!"PASS addressed pivots with normalized rows preserve two projected rows and infeasible={reached.1}, recorded charge {reached.2}"
