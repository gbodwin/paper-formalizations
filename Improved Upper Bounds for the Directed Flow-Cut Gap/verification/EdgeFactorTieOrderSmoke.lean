import DirectedFlowCutGap.EdgeFactorTieOrder
import DirectedFlowCutGap.EdgeFactorOrderedGeneration
import DirectedFlowCutGap.EdgeFactorOrientation
import DirectedFlowCutGap.EdgeFactorWeakConnectivityCheck

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)

private def triangle : Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => v.val == (u.val+1)%3

private def graphOf {n : Nat} (edges : List (Fin n × Fin n)) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => (u,v) ∈ edges

private def beforeSwap {n : Nat} (A : Adjacency n) : Bool :=
  EdgeFactorOrientation.preferred A && EdgeFactorWeakConnectivity.check A

def main : IO Unit := do
  let swapped := EdgeFactorDegreeOrder.relabel (Equiv.swap (0 : Fin 3) 1) triangle
  unless EdgeFactorDegreeOrder.degreeOrdered triangle && EdgeFactorDegreeOrder.degreeOrdered swapped &&
      EdgeFactorTieOrder.check triangle && !EdgeFactorTieOrder.check swapped do
    throw (IO.userError "equal-degree swaps failed to retain the smaller triangle labeling")
  IO.println "PASS the degree-sorted triangle retains one orientation under same-degree transpositions"
  let candidates := (EdgeFactorOrderedGeneration.edgeLists 4).map graphOf
  let before := candidates.filter beforeSwap
  let after := before.filter EdgeFactorTieOrder.check
  unless after.length < before.length && 0 < after.length do
    throw (IO.userError "the equal-degree filter did not reduce the old exact search domain")
  IO.println s!"PASS four vertices reduce eligible supports from {before.length} to {after.length}"
