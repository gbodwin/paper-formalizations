import DirectedFlowCutGap.MachineCheckedFallbackInventory

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)

def main : IO Unit := do
  let A : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
  let excluded : Adjacency 3 := #v[#v[true,false,true],#v[false,false,false],#v[true,false,false]]
  let removed : Finset (Fin 3 × Fin 3) := {(0,0),(0,2),(2,0)}
  let observed := MachineCheckedInventoryArcScan.scan A excluded
  let full := MachineCheckedInventoryArcScan.scan A (Vector.replicate 3 (Vector.replicate 3 false))
  unless observed.1 == [(0,1),(1,2)] && observed.2 > 0 && full.1 == [(0,1),(0,2),(1,2)] do
    throw (IO.userError "the checked graph and exclusion flags changed the eligible arc order")
  IO.println s!"PASS checked graph and exclusion reads preserve two ordered arcs, recorded {observed.2}"

  let demands : List (Fin 3 × Fin 3) := [(0,2)]
  let checked := MachineCheckedFallbackInventory.buildUsingFlags A demands excluded
  let prepared := MachineCheckedFallbackInventory.build A demands removed
  unless checked.1 == prepared.1 && checked.2 == prepared.2+observed.2 && checked.1.isEmpty && checked.2 < 17907802 do
    throw (IO.userError "the checked flags altered the prepared inventory or omitted the scan cost")
  IO.println s!"PASS the excluded direct arc blocks any feasible retained cut, recorded {checked.2}"
