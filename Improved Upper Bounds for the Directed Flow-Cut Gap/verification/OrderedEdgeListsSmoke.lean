import DirectedFlowCutGap.EdgeFactorOrderedGeneration

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeFactorRegions (Edge pairs)

private def matrix {n : ℕ} (edges : List (Edge n)) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide ((u,v) ∈ edges)

private def check (n : ℕ) : IO Unit := do
  let all := (pairs n).filter fun edge => decide (edge.1 ≠ edge.2)
  let reference := all.sublists.filter fun edges => EdgeFactorDegreeOrder.degreeOrdered (matrix edges)
  let generated := EdgeFactorOrderedGeneration.edgeLists n
  unless generated.length == reference.length && reference.all generated.contains &&
      generated.all reference.contains do
    throw (IO.userError s!"ordered support generation changed the loopless graph set at {n} vertices")
  IO.println s!"PASS {n} vertices retain all {generated.length} degree-ordered loopless supports"

def main : IO Unit := do
  for n in [0,2,3,4] do
    check n
