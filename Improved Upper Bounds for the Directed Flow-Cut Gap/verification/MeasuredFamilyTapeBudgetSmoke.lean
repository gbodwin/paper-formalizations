import DirectedFlowCutGap.MeasuredFamilySampler

open DirectedFlowCutGap

private def huge : Nat := 2^90+5
private def slots := [0,1,2]

private def checkedDraw (tape : List Bool) : IO
    (Option ((Option Nat × Nat) × EncodedSolverBits.Tape) × Nat) := do
  let drawn := MeasuredFamilySampler.draw slots huge tape
  unless drawn.2 ≤ MeasuredFamilySampler.tapeBudget slots.length huge.size tape.length do
    throw (IO.userError "short-tape draw exceeded the stored-width budget")
  pure drawn

def main : IO Unit := do
  let selected ← checkedDraw [true,true,false,false,true]
  match selected.1 with
  | some ((some 0,_),([true],4)) =>
    IO.println s!"PASS 91-bit trial count retains rejection, cut zero and the final bit at {selected.2} work"
  | _ => throw (IO.userError "large capped trial draw did not leave the expected suffix")
  let depleted ← checkedDraw [true,true]
  unless depleted.1.isNone do
    throw (IO.userError "a rejected word with no following bits did not exhaust the tape")
  IO.println s!"PASS 91-bit trial count exhausts a two-bit rejected tape at {depleted.2} work"
  let empty ← checkedDraw []
  unless empty.1.isNone do
    throw (IO.userError "a nonempty family produced a frame on an empty tape")
  IO.println s!"PASS empty tape has a bound in the stored trial-word width at {empty.2} work"
