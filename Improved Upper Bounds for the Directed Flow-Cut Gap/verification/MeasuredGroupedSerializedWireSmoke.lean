import DirectedFlowCutGap.MeasuredGroupedSerializedWire

open DirectedFlowCutGap
open BinaryRational (one)

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def graph : BinaryFractionalWalkOracle.Adjacency 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v
private def demands (u v : Fin 5) : Bool :=
  (u == 0 && v == 3) || (u == 1 && v == 4) || (u == 2 && (v == 3 || v == 4))
private def weights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if demands u v then one else half

private def mask {n : Nat} (cut : Finset (Fin n × Fin n)) : List Bool :=
  (DirectDemandWire.mask cut).toList.flatMap Vector.toList

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode graph weights
  let tape := [true,false,false,true]
  let encoded := MeasuredGroupedSerializedWire.run source 1 tape
  let some ⟨n,some ((some cut,fee),(rest,used))⟩ := encoded.1.bind MeasuredGroupedSerializedWire.decode
    | throw (IO.userError "the literal frame did not contain the selected cut")
  let some ((some original,referenceFee),(unread,consumed)) := (GroupedEdgeFairTape.draw graph weights 1 tape).1
    | throw (IO.userError "the reference did not return a cut")
  unless n == 5 && mask cut == mask original && fee == referenceFee &&
      rest == unread && used == consumed && rest == [true] && used == 3 &&
      encoded.2 ≤ MeasuredGroupedSerializedWire.budget source.length 1 tape.length do
    throw (IO.userError "literal output changed the reference cut, fee, suffix or bound")
  IO.println s!"PASS literal graph, addressed cut mask and output frame preserve the reference drawing, total recorded work {encoded.2}"
  let rejected := (MeasuredGroupedSerializedWire.run source 1 [true,false,true,true]).1.bind MeasuredGroupedSerializedWire.decode
  let some ⟨size,some ((none,_),(saved,count))⟩ := rejected
    | throw (IO.userError "bounded rejection did not keep its frame")
  let drained := (MeasuredGroupedSerializedWire.run source 1 []).1.bind MeasuredGroupedSerializedWire.decode
  let some ⟨emptySize,none⟩ := drained | throw (IO.userError "tape exhaustion did not keep its frame")
  let malformed := MeasuredGroupedSerializedWire.run (source++[false]) 1 tape
  unless size == 5 && emptySize == 5 && saved == [true] && count == 3 && malformed.1.isNone do
    throw (IO.userError "the literal output confused rejection, tape exhaustion or malformed input")
  IO.println "PASS exact bounded-rejection suffix, distinct exhaustion frame, and malformed-source refusal"
