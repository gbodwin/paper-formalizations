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
  let reference := PaidVertexAmplification.runWithSharedLiveStorage input round 0 1 3 plan 7 11
  let charged := PaidVertexAmplification.runWithStreamedSampleRestoration input round 0 1 3 plan 7 11
  let tape : Bits := [true,false,false,true,true]
  let old := reference tape
  let new := charged tape
  let some previous := old.1.1 | throw (IO.userError "the reference traversal returned no cut")
  let some reached := new.1.1 | throw (IO.userError "charged readback returned no cut")
  let .cut first := previous.output | throw (IO.userError "the reference traversal returned a non-cut")
  let .cut selected := reached.output | throw (IO.userError "charged readback returned a non-cut")
  unless first.toList == selected.toList && previous.suffix == [true] && reached.suffix == previous.suffix &&
    reached.dispatch == previous.dispatch && reached.readback == previous.readback &&
    reached.roundingAndSelection == previous.roundingAndSelection && new.1.2 == old.1.2 && new.2 > 0 do
    throw (IO.userError "readback changed the result, literal tape, or previous fees")
  IO.println "PASS streamed sample restoration preserves two successful samples, all prior fees and exact tape"
  let beforeFirst := reference []
  let afterFirst := charged []
  unless beforeFirst.1.1.isNone && afterFirst.1.1.isNone &&
    beforeFirst.1.2 == afterFirst.1.2 && afterFirst.2 > 0 do
    throw (IO.userError "fixed sample lookup changed rejected first sample")
  IO.println "PASS streamed sample controller preserves the rejected result on first-sample tape exhaustion"
  let beforeSecond := reference [true,false,true]
  let afterSecond := charged [true,false,true]
  unless beforeSecond.1.1.isNone && afterSecond.1.1.isNone &&
    beforeSecond.1.2 == afterSecond.1.2 && afterSecond.2 > afterFirst.2 do
    throw (IO.userError "second-sample exhaustion lost the readback charge or the failed result")
  IO.println "PASS streamed sample controller preserves the later exhaustion and charges the reached sample"
