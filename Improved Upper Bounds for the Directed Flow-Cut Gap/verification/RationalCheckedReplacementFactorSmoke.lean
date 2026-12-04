import DirectedFlowCutGap.RationalCheckedReplacementFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalCheckedReplacementFactor (evaluate)
open RationalExactEdgeOracle (arcSet)

private def shortcut : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
private def shortcutWeights : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,half,BinaryRational.one],#v[z,z,half],#v[z,z,z]]
private def cycleWeights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if cycle[s.val][t.val] then half else BinaryRational.zero

def main : IO Unit := do
  unless decide ((arcSet (RationalGreedyReplacementSubgraph.select shortcut shortcutWeights)).card = 2 ∧
      evaluate shortcut shortcutWeights = RationalInstanceEdgeFactor.least shortcut shortcutWeights ∧
      evaluate shortcut shortcutWeights = 1) do
    throw (IO.userError "a positive replacement must preserve the exact factor")
  IO.println "PASS the positive replacement removes the unit shortcut and retains exact factor one"
  unless decide (RationalGreedyReplacementSubgraph.select cycle cycleWeights = cycle ∧
      evaluate cycle cycleWeights = RationalInstanceEdgeFactor.least cycle cycleWeights ∧
      evaluate cycle cycleWeights = 2) do
    throw (IO.userError "the retained half-weight directed cycle should keep factor two")
  IO.println "PASS the unpruned half-weight cycle retains exact factor two"
