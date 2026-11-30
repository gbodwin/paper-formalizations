import DirectedFlowCutGap.PaidVertexAmplification

open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main : IO Unit := do
  let input : BinaryFractionalGuesses.Input 2 :=
    ⟨#v[#v[false,false],#v[false,false]],[],#v[one,one]⟩
  let row : FractionalCoverRawCore.RawRow 2 :=
    #v[RawNonnegativeRational.Code.one,RawNonnegativeRational.Code.one]
  let plan : PhysicalCoverReader.Plan 2 := .covers [row,row]
  let round : PaidVertexSampling.Runner 2 := fun _ _ tape =>
    match tape with
    | [] => (none,17)
    | bit::rest => (some ⟨#v[bit,!bit],rest,7⟩,11)
  let reference := PaidVertexAmplification.runWithPlanFrameStackWork input round 0 1 3 plan 7 11
  let shared := PaidVertexAmplification.runWithSharedLiveStorage input round 0 1 3 plan 7 11
  let tape : Bits := [true,false,false,true,true]
  let old := reference tape
  let new := shared tape
  let some previous := old.1.1 | throw (IO.userError "reference samples returned no cut")
  let some saved := new.1.1 | throw (IO.userError "shared storage returned no cut")
  let .cut first := previous.output | throw (IO.userError "reference samples returned a non-cut")
  let .cut selected := saved.output | throw (IO.userError "shared storage returned a non-cut")
  unless first.toList == selected.toList && previous.suffix == [true] && saved.suffix == previous.suffix &&
    saved.dispatch == previous.dispatch && saved.readback == previous.readback &&
    saved.roundingAndSelection == previous.roundingAndSelection && new.1.2 == old.1.2 && new.2 > old.2 do
    throw (IO.userError "shared frame storage changed the result, tape, or reference fees")
  IO.println "PASS two samples reuse the row interval and return the reference cut, fees, and exact unread tape"
  for short in [[],[true,false,true]] do
    let before := reference short
    let after := shared short
    unless before.1.1.isNone && after.1.1.isNone && before.1.2 == after.1.2 && after.2 > before.2 do
      throw (IO.userError "shared frame storage changed the reached exhaustion result")
  IO.println "PASS first- and second-sample exhaustion retain the complete failed result"
