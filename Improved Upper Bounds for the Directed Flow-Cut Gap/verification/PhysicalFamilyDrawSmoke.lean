import DirectedFlowCutGap.PhysicalFamilyDraw

open DirectedFlowCutGap

private def table : Vector (List Bool) 3 := #v[[false],[true,false],[]]
private def large : Nat := 2^90+5

def main : IO Unit := do
  let selected := PhysicalFamilyDraw.run table large [false,true,true]
  match selected.1 with
  | some ((some [],_),([true],2)) => pure ()
  | _ => throw (IO.userError "missing addressed empty payload or incorrect suffix")
  unless selected.2 ≤ PhysicalFamilyDraw.budget 3 2 large.size 3 do
    throw (IO.userError "addressed selection exceeded the width-based work budget")
  IO.println s!"PASS addressed draw reads a stored empty payload and retains suffix 1 at {selected.2} recorded work"
  let exhausted := PhysicalFamilyDraw.run table large [true,true]
  unless exhausted.1.isNone && exhausted.2 ≤ PhysicalFamilyDraw.budget 3 2 large.size 2 do
    throw (IO.userError "depleted tape reached a physical payload")
  IO.println s!"PASS addressed draw preserves depletion at {exhausted.2} recorded work"
  let rejected := PhysicalFamilyDraw.run table 1 [true,true,false]
  match rejected.1 with
  | some ((none,_),([false],2)) =>
    IO.println s!"PASS addressed draw preserves bounded rejection and suffix 0 at {rejected.2} work"
  | _ => throw (IO.userError "bounded rejection changed its output")
