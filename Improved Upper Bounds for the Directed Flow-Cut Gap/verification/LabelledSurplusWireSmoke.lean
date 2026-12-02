import DirectedFlowCutGap.LabelledSurplusWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic

def main : IO Unit := do
  let A : Adjacency 4 := Vector.ofFn fun i => Vector.ofFn fun j => decide (i = 0 ∧ j = 1)
  let positive : Fraction := ⟨(5 : Nat).bits, (4 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 4 := Vector.ofFn fun _ => Vector.ofFn fun _ => positive
  let source := MeasuredRescaleWire.encode A w
  let padded : List Bits := List.replicate 4 [true,false,false]
  let short := padded.take 3
  let outOfRange : List Bits := [false,true] :: padded.drop 1
  let incompatible : List Bits := [] :: padded.drop 1
  let unread := [true,false,true,false]
  let width := FairBitWords.width 8
  let enough := List.replicate width false ++ unread
  let selected := LabelledSurplusWire.draw source 2 padded 1 enough
  match selected.1 with
  | some ⟨4,some ((some cut,_),(rest,used))⟩ =>
    unless cut.card == 1 && decide ((0,1) ∈ cut) && rest == unread && used == width do
      throw (IO.userError "literal label words lost the original demanded edge or suffix")
  | _ => throw (IO.userError "valid graph and padded certificate were refused")
  IO.println s!"PASS original demanded edge with padded certificate, consumed {width}, exact suffix 1010, charge {selected.2}"
  let dynamic := fun words => (LabelledSurplusWire.draw source 2 words 1 enough).1.isNone
  unless dynamic short && dynamic outOfRange && dynamic incompatible &&
      (LabelledSurplusWire.draw [] 2 padded 1 enough).1.isNone do
    throw (IO.userError "malformed graph or label certificate was accepted")
  match (LabelledSurplusWire.draw source 2 padded 1 []).1, (LabelledSurplusWire.draw source 2 padded 0 unread).1 with
  | some ⟨4,none⟩, some ⟨4,some ((none,_),(rest,used))⟩ =>
    unless rest == unread && used == 0 do
      throw (IO.userError "zero-trial rejection consumed tape")
  | _, _ => throw (IO.userError "exhaustion and bounded rejection were not distinguished")
  IO.println "PASS malformed graph, label count, out-of-range label and incompatible label are refused, exhaustion and bounded rejection stay distinct"
