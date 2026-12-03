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

private def absent : StoredWalkRead.ReadArc 1 := fun _ _ => (none,0)

def main : IO Unit := do
  let vertices : List (Fin 4) := [2,1,0,3]
  let fuel : List (Fin 4) := [3,1]
  let store := (PhysicalAllowanceFields.prepare diamond diamondWeights).1
  let read := StoredGraphWalk.readArc store
  let physical := StoredWalkRead.rounds vertices read 3 fuel
  let prior := BinaryFractionalWalkOracle.rounds vertices diamond (cost diamondWeights) 3 fuel
  let visited := StoredWalkRead.listVisits vertices read 3 fuel
  unless observe physical.1 == observe prior.1 && physical.1.length == 4 && visited == 42 &&
      visited ≤ physical.2 do
    throw (IO.userError "tail walk changed the retained table order, equal-price path, or loop visits")
  IO.println s!"PASS reversed vertex order and tied distances preserve four ordered paths with {visited} list visits at {physical.2} work"
  let count := 50000
  let iterations : List (Fin 1) := List.replicate count 0
  let manyRounds := StoredWalkRead.rounds [0] absent 0 iterations
  unless manyRounds.1.length == 1 && manyRounds.2 == 8+23*count do
    throw (IO.userError "long fuel list changed the exact recurrence result or work")
  IO.println s!"PASS tail loop completes {count} rounds at {manyRounds.2} work"
  let largePass := StoredWalkRead.rounds iterations absent 0 [0]
  unless largePass.1.length == count && largePass.2 == 15+16*count do
    throw (IO.userError "long vertex pass changed the exact output length or work")
  IO.println s!"PASS tail pass retains {count} rows at {largePass.2} work"
