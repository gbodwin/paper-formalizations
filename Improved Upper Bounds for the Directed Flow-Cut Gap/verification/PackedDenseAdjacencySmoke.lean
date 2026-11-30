import DirectedFlowCutGap.AddressedClosedBooleanMatrix

open DirectedFlowCutGap

def main : IO Unit := do
  let table : RetainedGridState.PairFlags 42 :=
    Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val+1 = v.val)
  let tape := [true,false,true,false]
  let packed := AddressedClosedBooleanMatrix.packRetained table tape
  let size := packed.1.store.cells.size
  let fee := packed.2
  let known := AddressedClosedBooleanMatrix.readRetained packed.1 (m := 42) 20 21
  let absent := AddressedClosedBooleanMatrix.readRetained packed.1 (m := 42) 21 20
  unless size == 16441 && fee == 8095795033 && known.1 && !absent.1 && packed.1.source == tape do
    throw (IO.userError "packed adjacency changed its addressed entries or tape")
  IO.println s!"PASS 1,764 addressed cells, {size} packed records, {fee} recorded work"
