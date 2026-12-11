import DirectedFlowCutGap.MachineCycleFirstFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let cycle : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let one : Fraction := ⟨[true],(17 : Nat).bits,by decide⟩
  let two : Fraction := ⟨(2 : Nat).bits,(34 : Nat).bits,by decide⟩
  let lengths : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if cycle[s.val][t.val] then if s.val == 0 then one else two else zero
  let source := MeasuredRescaleWire.encode cycle lengths
  let result := MachineCycleFirstFactor.evaluateSource source
  let some cycleFactor := result.1 | throw (IO.userError "checked cycle frame did not parse")
  unless cycleFactor.factor == 2 && cycleFactor.calls == 0 && cycleFactor.trialWork == 0 &&
      cycleFactor.setup > 0 && result.2 > 0 do
    throw (IO.userError "the equal rational cycle did not take the checked scalar path")
  IO.println s!"PASS literal unequal encodings of a uniform 18-cycle give factor 2 without trials, setup {cycleFactor.setup}, parse {result.2}"

  let other : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,true]]
  let half : Fraction := ⟨[true],(2 : Nat).bits,by decide⟩
  let otherLengths : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t => if other[s.val][t.val] then half else zero
  let otherSource := MeasuredRescaleWire.encode other otherLengths
  let checked := MachineCycleFirstFactor.evaluateSource otherSource
  let engine := MachineCheckedTrialGraphFallback.engine otherSource.length
  let previous := MachineCheckedInventoryFactorSearch.runUsing engine other otherLengths
  let rejected := MachineUniformCycleRecognition.certify 3 other otherLengths
  let some graphFactor := checked.1 | throw (IO.userError "checked general frame did not parse")
  unless rejected.1.isNone && graphFactor.factor == previous.factor && graphFactor.factor == 2 &&
      graphFactor.calls == previous.calls && graphFactor.calls == 2 && graphFactor.trialWork == previous.trialWork &&
      graphFactor.setup == previous.setup+rejected.2+2 do
    throw (IO.userError "the rejected cycle gate changed the general factor or trial path")
  IO.println s!"PASS a loop rejects the uniform cycle and preserves factor 2 and both general trials, guard {rejected.2}"

  let malformed := MachineCycleFirstFactor.evaluateSource []
  unless malformed.1.isNone do
    throw (IO.userError "the malformed factor frame was accepted")
  IO.println "PASS malformed literal input returns no exact factor"
