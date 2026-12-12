import DirectedFlowCutGap.AddressedReflexiveCorridor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)

private def graph : Adjacency 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def half : Fraction := ⟨[true],[false,true],by decide⟩

private def weights : Weights 3 := Vector.replicate 3 (Vector.replicate 3 half)

def main : IO Unit := do
  let closure := AddressedReflexiveClosure.run graph
  let kept := AddressedReflexiveCorridor.build graph weights []
  let paid := AddressedReflexiveCorridor.build graph weights [true]
  let searched := AddressedReflexiveCorridor.search graph weights [true,true]
    BinaryRational.one [true] [false,true]
  unless closure.1[0][2] && closure.1[2][2] && !closure.1[2][0] &&
      decide (kept.1 = graph) &&
      decide (paid.1 = Vector.replicate 3 (Vector.replicate 3 false)) && !searched.1 do
    throw (IO.userError "Boolean closure changed the reflexive reach flags or the corridor")
  unless decide (closure.2 ≤ AddressedReflexiveClosure.budget 3 ∧
      kept.2 ≤ AddressedReflexiveCorridor.preparationBudget 3 3 ∧
      paid.2 ≤ AddressedReflexiveCorridor.preparationBudget 3 3 ∧
      searched.2 ≤ AddressedReflexiveCorridor.searchBudget 3 3) do
    throw (IO.userError "Boolean closure or corridor search exceeded its verified allowance")
  IO.println "PASS charged Boolean light closure preserves the exact reflexive corridor and support search"
