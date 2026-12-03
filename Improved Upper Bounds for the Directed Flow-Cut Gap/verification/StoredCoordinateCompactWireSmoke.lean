import DirectedFlowCutGap.MeasuredChargedCompactWire

open DirectedFlowCutGap
open BinaryRational (Fraction one zero)

private def dense : BinaryFractionalWalkOracle.Adjacency 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def denseWeights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u == 0 && v == 1 then zero else one

private def triangleArc (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

private def triangle : BinaryFractionalWalkOracle.Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => triangleArc u v

private def half : Fraction := ⟨(2^79 : Nat).bits,(2^80 : Nat).bits,by
  rw [BinaryArithmetic.value_bits]
  decide⟩

private def triangleWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if triangleArc u v then half else zero

private def triangleFrame : List Bool := MeasuredRescaleWire.encode triangle triangleWeights
private def two : List Bool := (2 : Nat).bits

private def wideTrials : Nat := 2^90+5

private def checkFrames (label : String) (source bound tape : List Bool) (trials : Nat) : IO Unit := do
  let plain := MeasuredChargedCompactWire.runWithStoredEntries source bound trials tape
  let linear := MeasuredChargedCompactWire.runLinearWithStoredEntries source bound trials tape
  let prior := MeasuredChargedCompactWire.runWithRetainedGroups source bound trials tape
  let priorLinear := MeasuredChargedCompactWire.runLinearWithRetainedGroups source bound trials tape
  unless plain.1 == prior.1 && linear.1 == priorLinear.1 do
    throw (IO.userError "reading addressed threshold coordinates changed a serialized frame")
  let extra := MeasuredOrientedFamilyWire.storedEntrySourceOverhead source.length
  let overhead := MeasuredDistanceCoordinates.storedDistanceOverhead source.length+extra
  unless plain.2 ≤ prior.2+extra && linear.2 ≤ priorLinear.2+extra do
    throw (IO.userError "threshold table operations exceeded their additional recorded work")
  unless plain.2 ≤ MeasuredChargedCompactWire.storedGraphBudget source.length bound.length trials.size tape.length+overhead &&
      linear.2 ≤ MeasuredChargedCompactWire.linearStoredGraphBudget source.length bound.length trials.size tape.length+overhead do
    throw (IO.userError "physical sampler work exceeded its trial-width and tape-length budget")
  IO.println s!"PASS {label} matches serialized bytes at {plain.2} and {linear.2} work"

def main : IO Unit := do
  checkFrames "wide rational weights and early acceptance" triangleFrame two [false,false,true,false] wideTrials
  checkFrames "wide trial counter after one rejection" triangleFrame two [true,true,false,false,true,false] wideTrials
  checkFrames "wide trial counter on a depleted tape" triangleFrame two [true,true] wideTrials
  checkFrames "ordinary bounded rejection" triangleFrame two [true,true,false,true] 1
  let unused := [true,false]
  let zeroTrial := MeasuredChargedCompactWire.runWithStoredEntries triangleFrame two 0 unused
  match zeroTrial.1.bind MeasuredGroupedSerializedWire.decode with
  | some ⟨3,some ((none,_),(remaining,0))⟩ =>
    unless remaining == unused do
      throw (IO.userError "zero trials did not preserve the entire tape")
  | _ => throw (IO.userError "zero trials did not produce an encoded bounded rejection")
  checkFrames "zero trials leave the tape unread" triangleFrame two unused 0
  checkFrames "insufficient allowance" triangleFrame (1 : Nat).bits [false,false] wideTrials
  checkFrames "dense allowance one" (MeasuredRescaleWire.encode dense denseWeights) (1 : Nat).bits [false,false,true] wideTrials
  checkFrames "invalid encoding" [] two [false,false] wideTrials
  let zero : BinaryFractionalWalkOracle.Adjacency 0 := #v[]
  let zeroWeights : RationalEdgeThresholds.Weights 0 := #v[]
  let zeroBits := MeasuredRescaleWire.encode zero zeroWeights
  checkFrames "valid empty graph and separate linear refusal" zeroBits (0 : Nat).bits [false,false] wideTrials
  let unitWeight (u v : Fin 5) := (u == 0 && v == 3) || (u == 1 && v == 4) || (u == 2 && (v == 3 || v == 4))
  let ordinaryHalf : Fraction := ⟨[true],[false,true],by decide⟩
  let reverseWeights : RationalEdgeThresholds.Weights 5 :=
    Vector.ofFn fun u => Vector.ofFn fun v => if unitWeight u v then one else ordinaryHalf
  let reverseFrame := MeasuredRescaleWire.encode dense reverseWeights
  let reverseTape := [false,false,false,false,true]
  let allowance := (16 : Nat).bits
  let frame := MeasuredChargedCompactWire.runWithStoredEntries reverseFrame allowance 1 reverseTape
  unless frame.1.isSome do throw (IO.userError "the reversed family did not emit a frame")
  checkFrames "reversed orientation on a dense graph" reverseFrame allowance reverseTape 1
