import DirectedFlowCutGap.MeasuredCompactLinearWire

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

private def evaluate (tape : List Bool) : IO (Option (Σ n, GroupedEdgeFairTape.Draw n) × Nat) := do
  let result := MeasuredCompactLinearWire.run triangleFrame two 1 tape
  unless result.2 ≤ MeasuredCompactLinearWire.budget triangleFrame.length two.length 1 tape.length do
    throw (IO.userError "measured literal compact work exceeded its budget")
  pure (result.1.bind MeasuredGroupedSerializedWire.decode,result.2)

def main : IO Unit := do
  let selected ← evaluate [false,false,true,false]
  match selected.1 with
  | some ⟨3,some ((some cut,fee),(rest,used))⟩ =>
    unless cut.card == 3 && fee == 430 && rest == [true,false] && used == 2 do
      throw (IO.userError "composed success changed the cut, fee or tape")
  | _ => throw (IO.userError "expected a measured selected compact cut frame")
  IO.println s!"PASS wide literal compact success preserves fee 430 and unread 10 at {selected.2} recorded units"
  let rejected ← evaluate [true,true,false,true]
  match rejected.1 with
  | some ⟨3,some ((none,fee),(rest,used))⟩ =>
    unless fee == 474 && rest == [false,true] && used == 2 do
      throw (IO.userError "composed bounded rejection changed its tape observations")
  | _ => throw (IO.userError "expected a measured bounded-rejection frame")
  let depleted ← evaluate [false]
  match depleted.1 with
  | some ⟨3,none⟩ => pure ()
  | _ => throw (IO.userError "expected a separate encoded depleted outcome")
  IO.println s!"PASS measured literal bounded rejection preserves fee 474 and unread 01 at {rejected.2} work. Depletion is encoded"
  let denseBits := MeasuredRescaleWire.encode dense denseWeights
  let denseResult := MeasuredCompactLinearWire.run denseBits (1 : Nat).bits 1 [false,false,true]
  match denseResult.1.bind MeasuredGroupedSerializedWire.decode with
  | some ⟨5,some ((some cut,_),(rest,used))⟩ =>
    unless cut.card == 19 && rest == [true] && used == 2 do
      throw (IO.userError "dense measured compact cut or suffix did not match")
  | _ => throw (IO.userError "expected the dense original compact frame")
  unless (MeasuredCompactLinearWire.run triangleFrame (1 : Nat).bits 1 [false,false]).1.isNone &&
      (MeasuredCompactLinearWire.run [] two 1 [false,false]).1.isNone do
    throw (IO.userError "a failed allowance or malformed graph reached the independent frame")
  let zero : BinaryFractionalWalkOracle.Adjacency 0 := #v[]
  let zeroWeights : RationalEdgeThresholds.Weights 0 := #v[]
  let zeroBits := MeasuredRescaleWire.encode zero zeroWeights
  unless (MeasuredCompactOriginalWire.run zeroBits (0 : Nat).bits 1 [false,false]).1.isSome &&
      (MeasuredCompactLinearWire.run zeroBits (0 : Nat).bits 1 [false,false]).1.isNone do
    throw (IO.userError "linear support screening and unguarded zero-vertex execution disagree")
  IO.println "PASS dense allowance one emits the 19-arc cut and unread bit. Allowance, input and horizon refusals are checked"
