import DirectedFlowCutGap.PaidVertexAmplification

open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main : IO Unit := do
  let input : BinaryFractionalGuesses.Input 2 :=
    ⟨#v[#v[false, false], #v[false, false]], [], #v[one, one]⟩
  let row : FractionalCoverRawCore.RawRow 2 :=
    #v[RawNonnegativeRational.Code.one, RawNonnegativeRational.Code.one]
  let plan : PhysicalCoverReader.Plan 2 := .covers [row, row]
  let round : PaidVertexSampling.Runner 2 := fun _ _ tape =>
    match tape with
    | [] => (none, 17)
    | bit :: rest => (some ⟨#v[bit, !bit], rest, 7⟩, 11)
  let original := PaidVertexAmplification.runWithPlanAddressedStackWork input round 0 1 3 plan 7 11
  let temporary := PaidVertexAmplification.runWithDirectSampleStorage input round 0 1 3 plan 7 11
  let tape : Bits := [true, false, false, true, true]
  let old := original tape
  let new := temporary tape
  let some before := old.1.1 | throw (IO.userError "the reference amplifier returned no cut")
  let some after := new.1.1 | throw (IO.userError "the frame-aware amplifier returned no cut")
  let .cut earlier := before.output | throw (IO.userError "the reference amplifier returned a non-cut")
  let .cut selected := after.output | throw (IO.userError "the frame-aware amplifier returned a non-cut")
  unless earlier.toList == selected.toList && before.suffix == [true] && after.suffix == before.suffix &&
      after.dispatch == before.dispatch && after.readback == before.readback &&
      after.roundingAndSelection == before.roundingAndSelection && new.1.2 == old.1.2 && new.2 > old.2 do
    throw (IO.userError "addressed frame work changed the selected cut, tape, or existing fees")
  IO.println "PASS two samples preserve the selected cut, unread tape, and reference fees with direct addressed sample storage"
  for short in [[], [true, false, true]] do
    let first := original short
    let reached := temporary short
    unless first.1.1.isNone && reached.1.1.isNone && first.1.2 == reached.1.2 && reached.2 > first.2 do
      throw (IO.userError "addressed frames changed a reached amplification failure")
  IO.println "PASS exhaustion in the first or second sample preserves the complete failed result and adds direct addressed sample work"
