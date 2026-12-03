import DirectedFlowCutGap.CheckedCompactFairTapeWire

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

def main : IO Unit := do
  let requested := (2 : Nat).bits
  let compressed := CheckedCompactGroupedSupport.checked triangle triangleWeights requested
  unless compressed.map List.length == some 2 &&
      (CheckedCompactGroupedSupport.checked triangle triangleWeights (1 : Nat).bits).isNone &&
      ActualGroupedMarginal.allowance triangle triangleWeights == 2 do
    throw (IO.userError "the compressed triangle did not meet exactly its original allowance")
  IO.println "PASS compressed triangle keeps exact allowance two, with two instead of four slots"
  let denseResult := CheckedCompactGroupedSupport.checked dense denseWeights (1 : Nat).bits
  unless denseResult.map List.length == some 2 &&
      (CheckedCompactGroupedSupport.checked dense denseWeights (0 : Nat).bits).isNone do
    throw (IO.userError "dense compact candidate did not keep allowance one")
  IO.println "PASS dense compact candidate keeps actual allowance one and rejects zero"
  match CheckedCompactFairTape.draw triangle triangleWeights requested 1 [false,false,false,true] with
  | some (some ((some cut,_),(rest,used))) =>
    unless cut.card == 3 && rest == [false,true] && used == 2 do
      throw (IO.userError "accepted compact draw lost its cut or suffix")
  | _ => throw (IO.userError "expected a chosen compact cut")
  unless (CheckedCompactFairTape.draw triangle triangleWeights (1 : Nat).bits 1 [true]).isNone do
    throw (IO.userError "a failed compact allowance check reached the draw")
  match CheckedCompactFairTape.draw triangle triangleWeights requested 1 [true,true,false,true] with
  | some (some ((none,_),(rest,used))) =>
    unless rest == [false,true] && used == 2 do
      throw (IO.userError "bounded rejection lost its unread suffix")
  | _ => throw (IO.userError "expected bounded rejection at index three")
  match CheckedCompactFairTape.draw triangle triangleWeights requested 1 [false] with
  | some none => pure ()
  | _ => throw (IO.userError "expected a separate depleted compact draw")
  IO.println "PASS compact draw consumes two bits and preserves the suffix. Refusal, rejection, and depletion are distinct"

  let source := MeasuredRescaleWire.encode triangle triangleWeights
  let framed := CheckedCompactFairTapeWire.frameLinear source requested 1 [false,false,true]
  match framed.bind MeasuredGroupedSerializedWire.decode with
  | some ⟨3, some ((some cut,_),(rest,used))⟩ =>
    unless cut.card == 3 && rest == [true] && used == 2 do
      throw (IO.userError "literal compact sampler lost the cut or unread bit")
  | _ => throw (IO.userError "expected compact draw from the original graph frame")
  unless (CheckedCompactFairTapeWire.draw [] requested 1 [false,false]).isNone do
    throw (IO.userError "malformed literal compact input reached a draw")
  IO.println "PASS decoded compact frame contains the verified triangle cut and exact unread bit. Malformed graph refused"
  let emptyRow : GroupedCutRows 2 := GroupedCutRows.select fun _ => false
  let singleton (target : Fin 2 × Fin 2) : GroupedCutRows 2 :=
    GroupedCutRows.select fun e => e == target
  let sample := [emptyRow,singleton (0,0),emptyRow,singleton (0,1),singleton (1,0),singleton (1,1)]
  let distinct := MeasuredDistinctCutSupport.run sample
  unless distinct.1 == 5 && distinct.2 ≤ MeasuredDistinctCutSupport.budget 2 sample.length 2 do
    throw (IO.userError "addressed cut support count lost distinct masks or included a repeated slot")
  IO.println s!"PASS measured support counts five distinct cuts across six slots at {distinct.2} recorded units"
