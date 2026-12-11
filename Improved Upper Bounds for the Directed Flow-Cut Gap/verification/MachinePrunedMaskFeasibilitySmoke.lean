import DirectedFlowCutGap.MachinePrunedMaskFeasibility
import DirectedFlowCutGap.MachineCheckedFallbackInventory
import DirectedFlowCutGap.MachineCheckedMaskEnumeration

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge corridorFeasible)
open StoredCorridorCutMask (toCut)

def main : IO Unit := do
  let graph : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let demands : List (Edge 3) := [(0,2)]
  let eligible : List (Edge 3) := [(0,1),(1,2)]
  let distinct : eligible.Nodup := by decide
  let reached := MachinePrunedMaskFeasibility.build graph demands eligible distinct
  let reference := (eligible.reverse.sublists.map List.toFinset).filter (corridorFeasible graph demands)
  unless reached.1.map toCut == reference && reached.1.length == 3 && reached.2 > 0 do
    throw (IO.userError "pruned addressed masks changed the ordered feasible inventory")
  IO.println s!"PASS addressed pruning preserves three ordered feasible masks, recorded {reached.2}"

  let direct : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
  let stopped := MachinePrunedMaskFeasibility.build direct demands eligible distinct
  let expanded := MachineCheckedMaskEnumeration.enumerate eligible
  let tests := expanded.1.map (MachineCheckedCorridorMask.check direct demands)
  let expandedCost := expanded.2 + (tests.map Prod.snd).sum
  let actual := MachineCheckedFallbackInventory.build direct demands {(0,2)}
  unless stopped.1.isEmpty && (tests.all fun row => !row.1) &&
      stopped.2 < expandedCost && actual.1.isEmpty && actual.2 == stopped.2 do
    throw (IO.userError "an unremovable direct arc did not stop the addressed search at its root")
  IO.println s!"PASS the rejected completion skips the exhaustive inventory, recorded {stopped.2} of {expandedCost} reference units"
