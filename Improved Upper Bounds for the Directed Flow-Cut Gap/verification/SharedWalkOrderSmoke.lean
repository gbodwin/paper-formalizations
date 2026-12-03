import DirectedFlowCutGap.StoredWalkRead
import DirectedFlowCutGap.StoredGraphWalk

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency Table)
open RationalEdgeThresholds (Weights cost)

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩

private def diamondWeights : Weights 4 := Vector.ofFn fun _ => Vector.ofFn fun _ => half

private def observe (table : Table 4) := table.map fun (vertex,candidate) =>
  (vertex.val,candidate.edges.map (fun edge : Fin 4 × Fin 4 => (edge.1.val,edge.2.val)),candidate.cost.num,candidate.cost.den)

def main : IO Unit := do
  let vertices : List (Fin 4) := [2,1,0,3]
  let fuel : List (Fin 4) := [3,1]
  let store := (PhysicalAllowanceFields.prepare diamond diamondWeights).1
  let read := StoredGraphWalk.readArc store
  let physical := StoredWalkRead.rounds vertices read 3 fuel
  let prior := BinaryFractionalWalkOracle.rounds vertices diamond (cost diamondWeights) 3 fuel
  let separate := StoredWalkRead.listVisits vertices read 3 fuel
  let shared := StoredWalkRead.sharedListVisits vertices read 3 fuel
  unless observe physical.1 == observe prior.1 && physical.1.length == 4 &&
      separate == 42 && shared == 30 && physical.2 == 12947621 do
    throw (IO.userError "sharing the retained order changed the path, the visit bound or the work")
  IO.println s!"PASS order sharing reduces modeled traversals from {separate} to {shared}, preserving four paths and their exact work"
  let unavailable : StoredWalkRead.ReadArc 1 := fun _ _ => panic! "unexpected shared target scan"
  let targetOnly := StoredWalkRead.rounds [0] unavailable 0 [0,0]
  let emptyFuel := StoredWalkRead.sharedListVisits [0] unavailable 0 []
  unless targetOnly.1.length == 1 && targetOnly.2 == 54 && emptyFuel == 0 &&
      StoredWalkRead.sharedListVisits [0] unavailable 0 [0,0] == 7 do
    throw (IO.userError "sharing the target-only pass changed its reached work or scanned an arc")
  IO.println "PASS target-only passes avoid arc reads, and no fuel avoids every list traversal"
