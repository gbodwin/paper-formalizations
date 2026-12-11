import DirectedFlowCutGap.MachineCheckedMaskEnumeration
import DirectedFlowCutGap.MachineCheckedCorridorMask

open DirectedFlowCutGap
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask toCut)

def main : IO Unit := do
  let mask : Mask 2 := #v[false,false,true,true]
  let written := MachineRowMajorMaskRead.write mask (0,1) true
  let erased := MachineCheckedCorridorMask.erase written.1 (1,0)
  unless mask.toList == [false,false,true,true] && written.1.toList == [false,true,true,true] &&
      erased.1.toList == [false,true,false,true] && written.2 > 0 && erased.2 > 0 do
    throw (IO.userError "checked updates changed a transposed cell or the retained mask")
  IO.println s!"PASS checked inclusion and removal patch distinct cells, recorded {written.2}/{erased.2}"

  let edges : List (Edge 3) := [(0,1),(1,2)]
  let generated := MachineCheckedMaskEnumeration.enumerate edges
  let reference := MeasuredFallbackCutMasks.enumerate edges
  unless generated.1 == reference.1 && generated.1.length == 4 && generated.2 > 0 do
    throw (IO.userError "single-slot writes changed the order of exhaustive subset masks")
  IO.println s!"PASS single-slot construction preserves four ordered masks, recorded {generated.2}"
