import DirectedFlowCutGap.PhysicalCutSelection

open DirectedFlowCutGap

private def family : List (GroupedCutRows 3) :=
  [⟨[(0,1)],by decide⟩,⟨[(1,2),(2,0)],by decide⟩,⟨[],by decide⟩]
private def huge : Nat := 2^90+5

private def runCase (label : String) (trials : Nat) (tape : List Bool) : IO Unit := do
  let result := PhysicalCutSelection.run family trials tape
  let original := MeasuredGroupedSerializedWire.writeRowDraw (MeasuredFamilySampler.draw family trials tape).1
  unless result.1 == original.1 &&
      result.2 ≤ PhysicalCutSelection.budget 3 family.length trials.size tape.length do
    throw (IO.userError "the physical payload selector changed the exact frame or exceeded its budget")
  IO.println s!"PASS {label} reproduces every frame bit at {result.2} work"

def main : IO Unit := do
  runCase "selected physical payload" huge [true,false,true]
  runCase "selected empty cut and unread tape" huge [false,true,true]
  runCase "explicit zero-trial bounded rejection" 0 [true,false]
  runCase "bounded rejection with unread tail" 1 [true,true,false]
  runCase "tape exhaustion after rejection" huge [true,true]
