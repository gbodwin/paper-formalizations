import DirectedFlowCutGap.MeasuredDemandStorage

open DirectedFlowCutGap BinaryArithmetic

private def comparable (result : BinaryAllocationTrace.Result) : Nat × List (Nat × Nat) :=
  (value result.stop,result.blocks.map (fun (root,width) => (value root,value width)))

def main : IO Unit := do
  let first : Bits := [true,false,true]
  let padded : Bits := [true,false,true,false,false]
  for dimension in [0,2,3] do
    let guide := MeasuredDemandStorage.schedule dimension
    let typed := EncodedArrayStorage.allocateTrace 5 guide
    let ordinary := MeasuredDemandStorage.allocate dimension first
    let paddedResult := MeasuredDemandStorage.allocate dimension padded
    unless comparable ordinary == typed && comparable paddedResult == typed &&
        0 < ordinary.charge && 0 < paddedResult.charge do
      throw (IO.userError "binary allocation changed the ordered array positions")
    IO.println s!"PASS dimension {dimension}, {typed.2.length} blocks, stop {typed.1}, charges {ordinary.charge}/{paddedResult.charge} for canonical/padded address"
