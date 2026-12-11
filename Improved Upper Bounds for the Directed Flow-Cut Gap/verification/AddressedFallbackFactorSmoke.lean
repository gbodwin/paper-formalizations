import DirectedFlowCutGap.MeasuredFallbackFactorSearch

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackFactorSearch (runWithAddressedHalf runWithBinarySearch)

private def arcs : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val+1)%3 = t.val)

private def lengths : Weights 3 :=
  let half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  Vector.ofFn fun s => Vector.ofFn fun t => if arcs[s.val][t.val] then half else BinaryRational.zero

def main : IO Unit := do
  let prior := runWithBinarySearch arcs lengths
  let actual := runWithAddressedHalf arcs lengths
  unless actual.factor == 2 && actual.calls == 2 && prior.factor == actual.factor && prior.calls == actual.calls &&
      prior.trialWork == actual.trialWork && actual.trialWork > 0 && prior.setup < actual.setup do
    throw (IO.userError "the checked addressed factor search changed the odd-cycle decision or oracle work")
  IO.println "PASS the actual odd-cycle factor is two and both exact trials retain their recorded work"
