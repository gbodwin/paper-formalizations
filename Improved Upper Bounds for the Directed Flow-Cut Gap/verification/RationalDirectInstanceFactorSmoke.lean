import DirectedFlowCutGap.RationalDirectInstanceFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalDirectInstanceFactor (evaluate recognize)

private def emptyGraph : Adjacency 0 := #v[]
private def emptyWeights : Weights 0 := #v[]

private def chain : Adjacency 6 := Vector.ofFn fun s => Vector.ofFn fun t =>
  decide (s.val + 1 = t.val)

private def unitWeights : Weights 6 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if chain[s.val][t.val] then BinaryRational.one else BinaryRational.zero

private def small : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
private def smallWeights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if small[s.val][t.val] then half else BinaryRational.zero

def main : IO Unit := do
  unless decide (recognize emptyGraph emptyWeights = some 0 ∧ evaluate emptyGraph emptyWeights = 0) do
    throw (IO.userError "the empty compulsory cut should certify factor zero")
  IO.println "PASS the empty compulsory cut directly certifies factor zero"
  unless decide (RationalInstanceEdgeFactor.endpointCap chain unitWeights = 5 ∧
      recognize chain unitWeights = some 1 ∧ evaluate chain unitWeights = 1) do
    throw (IO.userError "every unit arc in the chain should be compulsory")
  IO.println "PASS the five-arc unit chain directly certifies factor one above the endpoint bound shortcut"
  unless decide (recognize small smallWeights = none ∧
      evaluate small smallWeights = RationalInstanceEdgeFactor.least small smallWeights ∧
      evaluate small smallWeights = 1) do
    throw (IO.userError "the two light arcs require the exact fallback")
  IO.println "PASS the two light arcs decline the direct test and retain the original exact factor"
