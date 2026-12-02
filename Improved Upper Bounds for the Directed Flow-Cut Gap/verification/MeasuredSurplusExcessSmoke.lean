import DirectedFlowCutGap.MeasuredSurplusExcessWire
import DirectedFlowCutGap.MeasuredNormalizedSurplusWire

open DirectedFlowCutGap BinaryArithmetic BinaryRational BinaryFractionalWalkOracle
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide (j.val = i.val + 1 ∨ j.val ≤ i.val)
  let large : Fraction := ⟨(9 : Nat).bits, (20 : Nat).bits, by decide⟩
  let excessArc : Fraction := ⟨[true,false,false], (20 : Nat).bits ++ [false,false], by decide⟩
  let short : Fraction := ⟨[true], (140 : Nat).bits, by decide⟩
  let other : Fraction := ⟨[true], (330 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => if i < j then
      if i.val < 2 then large else if i.val == 2 then excessArc else short
      else other
  let source := MeasuredRescaleWire.encode A w
  let suffix : Bits := [true,false,true,false]
  let tape := List.replicate 5 false ++ suffix
  let paid := MeasuredSurplusExcessWire.draw source 1 tape
  let reference := SurplusExcessWire.draw source 1 tape
  match paid.1, reference with
  | some ⟨11,some ((some cut, charge),(rest,used))⟩,
      some ⟨11,some ((some expected,referenceCharge),(referenceRest,referenceUsed))⟩ =>
    unless cut == expected && cut.card == 1 && charge == referenceCharge &&
        rest == referenceRest && rest == suffix && used == referenceUsed && used == 5 &&
        0 < paid.2 && paid.2 ≤ MeasuredSurplusExcessWire.budget 11 source.length 1 &&
        (MeasuredNormalizedSurplusWire.draw source 1 tape).1.isNone do
      throw (IO.userError "literal positive-excess route changed the reference or entered the old guard")
  | _, _ => throw (IO.userError "literal positive-excess route refused the fixture")
  IO.println s!"PASS measured original positive-excess quota draw, five bits, exact unread tape, charge {paid.2}"

  let retained : Adjacency 11 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide (j.val = i.val + 1 ∨ j = i)
  let tenth : Fraction := ⟨[true], (10 : Nat).bits, by decide⟩
  let loopPrice : Fraction := ⟨[true], (176 : Nat).bits, by decide⟩
  let nearWeights : RationalEdgeThresholds.Weights 11 := Vector.ofFn fun i => Vector.ofFn fun j =>
    if i = j then loopPrice else tenth
  let nearSource := MeasuredRescaleWire.encode retained nearWeights
  let early := MeasuredSurplusExcessWire.draw nearSource 1 tape
  let old := MeasuredNormalizedSurplusWire.draw nearSource 1 tape
  match early.1, old.1 with
  | some ⟨11,some ((some cut,charge),(rest,used))⟩,
      some ⟨11,some ((some expected,expectedCharge),(expectedRest,expectedUsed))⟩ =>
    unless cut == expected && charge == expectedCharge && rest == expectedRest && used == expectedUsed &&
        early.2 == old.2 + 3 do
      throw (IO.userError "old-band route evaluated the refined cost or changed the draw")
  | _, _ => throw (IO.userError "old-band route failed to return the earlier cut")
  IO.println s!"PASS old-band draw skipped the excess test and matched the complete old draw, charge {early.2}"

  let rejected := MeasuredSurplusExcessWire.draw source 1 (List.replicate 5 true ++ suffix)
  let exhausted := MeasuredSurplusExcessWire.draw source 1 [false,false,false,false]
  let malformed := MeasuredSurplusExcessWire.draw [true] 1 tape
  match rejected.1, exhausted.1 with
  | some ⟨11,some ((none,_),(rest,used))⟩, some ⟨11,none⟩ =>
    unless rest == suffix && used == 5 && 0 < exhausted.2 && malformed.1.isNone do
      throw (IO.userError "guarded source, bounded rejection or short tape changed")
  | _, _ => throw (IO.userError "expected rejection and exhaustion on the refined route")
  IO.println s!"PASS literal rejection, tape exhaustion and malformed refusal, charges {rejected.2}, {exhausted.2}, {malformed.2}"
