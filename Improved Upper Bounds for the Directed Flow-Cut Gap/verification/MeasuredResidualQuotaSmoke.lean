import DirectedFlowCutGap.MeasuredResidualWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let eighth : Fraction := ⟨[true,false,false], [false,false,false,true,false], by decide⟩
  let ninth : Fraction := ⟨[true], (9 : Nat).bits, by decide⟩
  let price : RationalEdgeThresholds.Weights 2 := #v[#v[eighth,eighth],#v[ninth,eighth]]
  let support : Adjacency 2 := #v[#v[false,true],#v[true,false]]
  let scanned := MeasuredHeavyMask.scan support price
  unless scanned.1.1.toList.map Vector.toList == [[false,true],[false,false]] &&
      scanned.1.2.toList.map Vector.toList == [[false,false],[true,false]] &&
      scanned.2 > 0 && scanned.2 ≤ MeasuredHeavyMask.budget 2 8 do
    throw (IO.userError "paid mask missed padded equality, actual adjacency or the strict subthreshold arc")
  IO.println s!"PASS binary heavy mask at the padded 1/8 boundary, charge {scanned.2}"

  let A : Adjacency 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide (j.val = i.val + 1 ∨ j.val ≤ i.val)
  let tenth : Fraction := ⟨[true], (10 : Nat).bits, by decide⟩
  let quarter : Fraction := ⟨[true], (4 : Nat).bits, by decide⟩
  let loops : Fraction := ⟨[true], (176 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => if i = j then loops else if i < j then tenth else quarter
  let source := MeasuredRescaleWire.encode A w
  let suffix : Bits := [true,false,true,false]
  let usedTape := List.replicate 5 false ++ suffix
  let selected := MeasuredResidualWire.draw source 1 usedTape
  match selected.1, HeavyResidualSurplusQuotaWire.draw source 1 usedTape with
  | some ⟨11, some ((some cut, fee), (unread, used))⟩,
      some ⟨11, some ((some expected, referenceFee), (referenceTail, referenceUsed))⟩ =>
    unless cut == expected && cut.card == 56 &&
        decide (HeavyResidualSurplusQuota.heavy A w ⊆ cut) &&
        unread == suffix && unread == referenceTail && used == 5 && used == referenceUsed &&
        fee == referenceFee && 0 < selected.2 && selected.2 ≤ MeasuredResidualWire.budget 11 source.length 1 do
      throw (IO.userError "reached residual family changed the cut, fee or tape")
  | _, _ => throw (IO.userError "measured original residual frame did not return a cut")
  IO.println s!"PASS reached residual cut with 55 paid arcs and exact unread tape, charge {selected.2}"

  let rejected := MeasuredResidualWire.draw source 1 (List.replicate 5 true ++ suffix)
  let exhausted := MeasuredResidualWire.draw source 1 (List.replicate 4 false)
  match rejected.1, exhausted.1 with
  | some ⟨11,some ((none,_),(rest, used))⟩, some ⟨11,none⟩ =>
    unless rest == suffix && used == 5 && 0 < exhausted.2 &&
        exhausted.2 < selected.2 && rejected.2 < selected.2 do
      throw (IO.userError "the refused and exhausted branches did not skip the output lift")
  | _, _ => throw (IO.userError "expected one rejected draw and one exhausted original tape")
  IO.println s!"PASS bounded rejection and tape exhaustion preserved, charges {rejected.2} and {exhausted.2}"

  let light : RationalEdgeThresholds.Weights 11 := Vector.ofFn fun _ => Vector.ofFn fun _ => loops
  let outside := MeasuredResidualWire.draw (MeasuredRescaleWire.encode A light) 1 suffix
  let malformed := MeasuredResidualWire.draw [true] 1 suffix
  unless outside.1.isNone && malformed.1.isNone &&
      0 < malformed.2 && malformed.2 ≤ MeasuredResidualWire.budget 0 1 1 do
    throw (IO.userError "expected guarded and malformed original-source refusal")
  IO.println s!"PASS residual guard refusal and malformed frame, charges {outside.2} and {malformed.2}"
