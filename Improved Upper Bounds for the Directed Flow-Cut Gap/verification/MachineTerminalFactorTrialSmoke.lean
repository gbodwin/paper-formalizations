import DirectedFlowCutGap.MachineTerminalFactorSearch

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)

private def pair (a b : Edge 3) : Mask 3 :=
  (StoredCorridorCutMask.addEdge (StoredCorridorCutMask.addEdge (StoredCorridorCutMask.empty 3) a).1 b).1

def main : IO Unit := do
  let graph : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let weights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then half else zero
  let edges : Vector (Edge 3) 3 := #v[(0,1),(1,2),(2,0)]
  let cuts := [pair (0,1) (1,2),pair (1,2) (2,0),pair (2,0) (0,1)]
  let one := [true,false,false]
  let two := [false,true,false]
  let first := MachineTerminalFactorTrial.trial graph weights edges cuts one
  let second := MachineTerminalFactorTrial.trial graph weights edges cuts two
  let oldFirst := MeasuredRawFactorTrial.decisionTrial graph weights edges cuts one
  let oldSecond := MeasuredRawFactorTrial.decisionTrial graph weights edges cuts two
  unless first.1 == oldFirst.1 && second.1 == oldSecond.1 && first.1 != second.1 do
    throw (IO.userError "addressed terminal checking changed the raw trial decision")
  IO.println s!"PASS addressed terminal factor trials retain the two distinct reference decisions, charges {first.2}/{second.2}"

  let some reached := MachineTerminalFactorSearch.run graph weights edges cuts [true,true,false] |
    throw (IO.userError "the addressed interval search did not return")
  let expect := RationalInstanceEdgeFactor.bisectCounted
    (fun k => (MachineTerminalFactorSearch.referenceDecision graph weights edges cuts k,0)) 2 1 3
  let canonicalFirst := MachineTerminalFactorTrial.trial graph weights edges cuts [true]
  let canonicalSecond := MachineTerminalFactorTrial.trial graph weights edges cuts [false,true]
  unless reached.factor == expect.1 && reached.trials == expect.2.1 &&
      reached.factor == 2 && reached.trials == 2 && reached.trialWork == canonicalFirst.2+canonicalSecond.2 do
    throw (IO.userError "the addressed interval search changed the factor, calls or trial work")
  IO.println s!"PASS padded addressed bisection returns factor {reached.factor} in {reached.trials} trials, charged {reached.trialWork}"
