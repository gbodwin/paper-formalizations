import DirectedFlowCutGap.AddressedQuadraticGraphSearch

open scoped NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded)
open RationalEdgeThresholds (Weights)

private def path : Adjacency 42 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def edgeWeight : Fraction := ⟨[true],[true,false,false,true,false,true],by decide⟩

private def weights : Weights 42 := Vector.replicate 42 (Vector.replicate 42 edgeWeight)

private theorem fits (s t : Fin 42) : StoredBounded weights[s.val][t.val] 7 := by
  simp only [weights,Vector.getElem_replicate]
  unfold StoredBounded edgeWeight
  decide

def main : IO Unit := do
  let multiplier := (DirectNaturalView.encode 82).1
  let result := AddressedQuadraticGraphSearch.run path weights [true] multiplier fits
  unless result.1 && decide (result.2 ≤ AddressedQuadraticGraphSearch.budget 42 41 7) do
    throw (IO.userError "the 41-arc original-total-one path must pass within the charged budget")
  IO.println "PASS the charged graph guard accepts the full 41-arc unit-budget path at factor one"
