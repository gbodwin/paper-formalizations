import DirectedFlowCutGap.PaidVertexSampling

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def keepsSample (arena : AddressedLiveSampleStore.Arena) : Bool :=
  match (AddressedLiveSampleLoad.load 2 arena [] []).1 with
  | some (frame,_) =>
    match frame.output with
    | .cut mask => mask.toList == [true,false] && frame.selectedFee == 2^69+3 &&
        frame.sampleFee == 2^71+5 && frame.measuredWork == 2^73+7
    | _ => false
  | none => false

def main : IO Unit := do
  let input : BinaryFractionalGuesses.Input 2 :=
    ⟨#v[#v[false,false],#v[false,false]],[],#v[one,one]⟩
  let costs : FractionalCoverRawCore.RawRow 2 :=
    #v[RawNonnegativeRational.Code.one,RawNonnegativeRational.Code.one]
  let plan : PhysicalCoverReader.Plan 2 := .covers [costs,costs]
  let round : PaidVertexSampling.Runner 2 := fun _ _ tape =>
    match tape with
    | [] => (none,17)
    | bit::rest => (some ⟨#v[bit,!bit],rest,7⟩,11)
  let initial := (AddressedLiveSampleStore.start (3 : ℕ).bits).1
  let firstSample : AddressedSampleFrameCodec.Frame 2 := ⟨.cut #v[true,false],2^69+3,2^71+5,2^73+7⟩
  let some arena := (AddressedLiveSampleStore.save initial [] firstSample []).1 |
    throw (IO.userError "the initially reserved sample could not be saved")
  let tape : Bits := [false,true,true,false]
  let result := PaidVertexSampling.fromPlanWithFrameStack input costs round 1 plan tape
  let some reached := PaidVertexSampling.fromPlanInArena input costs round 1 plan 1 arena tape |
    throw (IO.userError "the pair of rows did not fit in the reserved interval")
  let some ((.cut oldMask,oldFee),oldTape) := result.1.1 | throw (IO.userError "the reference returned no cut")
  let some ((.cut newMask,newFee),newTape) := reached.result.1.1 | throw (IO.userError "the arena returned no cut")
  unless oldMask.toList == newMask.toList && oldFee == newFee && oldTape == [true,false] && newTape == oldTape &&
      reached.result.1.2 == result.1.2 && reached.result.2 == result.2 && reached.transport > 0 &&
      reached.arena.memory.heap.take arena.memory.heap.length == arena.memory.heap && keepsSample reached.arena do
    throw (IO.userError "row selection changed the cut, charges, suffix, or other sample")
  IO.println "PASS two saved rows extend the same heap and preserve the previous sample, fees, cut, and tape"
  let some failed := PaidVertexSampling.fromPlanInArena input costs round 1 plan 1 reached.arena [true] |
    throw (IO.userError "the reused row interval was rejected")
  let expected := PaidVertexSampling.fromPlanWithFrameStack input costs round 1 plan [true]
  unless failed.result.1.1.isNone && expected.1.1.isNone && failed.result.1.2 == expected.1.2 &&
      failed.result.2 == expected.2 && failed.transport > 0 && keepsSample failed.arena do
    throw (IO.userError "a later exhaustion changed its own fees or an unrelated sample")
  IO.println "PASS second-row exhaustion in a reused interval preserves the failed result and the unrelated sample"
