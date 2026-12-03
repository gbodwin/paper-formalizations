import DirectedFlowCutGap.StoredDistanceTable

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency Table)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights cost)

private def edge (u v : Fin 4) : Bool :=
  ((u == 0) && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

private def graph : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v => edge u v

private def wideHalf : Fraction := ⟨(2^79 : Nat).bits,(2^80 : Nat).bits,by
  rw [BinaryArithmetic.value_bits]
  decide⟩

private def weights : Weights 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  if edge u v then wideHalf else zero

private def vertices : List (Fin 4) := List.finRange 4

private def observe (table : Table 4) := table.map fun (vertex,candidate) =>
  (vertex.val,candidate.edges.map (fun pair : Fin 4 × Fin 4 => (pair.1.val,pair.2.val)),candidate.cost.num,candidate.cost.den)

def main : IO Unit := do
  let store := (PhysicalAllowanceFields.prepare graph weights).1
  let present := StoredGraphWalk.readArc store (0 : Fin 4) (2 : Fin 4)
  let missing := StoredGraphWalk.readArc store (0 : Fin 4) (3 : Fin 4)
  unless present.1.map (fun value => (value.num,value.den)) == some (wideHalf.num,wideHalf.den) &&
      missing.1.isNone && present.2 ≤ StoredGraphWalk.readBudget 4 81 && missing.2 < present.2 do
    throw (IO.userError "physical adjacency or literal rational field changed")
  IO.println "PASS present arc returns both unreduced words and absent arc skips the fraction read"
  let physical := StoredWalkRead.rounds vertices (StoredGraphWalk.readArc store) (3 : Fin 4) vertices
  let prior := BinaryFractionalWalkOracle.rounds vertices graph (cost weights) 3 vertices
  unless (observe physical.1 == observe prior.1) && physical.1.length == 4 &&
      physical.2 ≤ prior.2+4*(4*(5*StoredGraphWalk.readBudget 4 81)) do
    throw (IO.userError "addressed walk changed retention, tie-breaking, or recorded work")
  IO.println s!"PASS physical walk matches all four retained raw distances and ordered paths at {physical.2} work"
  let current := StoredDistanceTable.binaryTableFlat graph weights.flatten
  let original := CachedDistanceTable.binaryTable graph weights
  let summarize (matrix : Vector (Vector (Option Fraction) 4) 4) :=
    matrix.toList.map fun row => row.toList.map (Option.map fun fraction => (fraction.num,fraction.den))
  unless summarize current.1 == summarize original.1 && current.2 ≤ StoredDistanceTable.tableBudget 4 81 do
    throw (IO.userError "the addressed graph store changed a raw distance-table entry or exceeded its budget")
  IO.println s!"PASS one addressed graph store preserves every raw distance entry and its reachability at {current.2} work"
