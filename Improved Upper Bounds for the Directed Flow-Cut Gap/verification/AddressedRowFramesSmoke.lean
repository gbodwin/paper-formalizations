import DirectedFlowCutGap.PaidVertexSampling

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def transport : IO Unit := do
  let frames : List (AddressedRowFrameWords.Frame 3) :=
    [⟨#v[true, false, true], 2^85+3, 0⟩, ⟨#v[false, true, false], 8, 2^96+9⟩]
  let some ([newer, earlier], work) := BinaryRowFrameCodec.run frames |
    throw (IO.userError "the addressed stack lost a saved word")
  unless newer.mask.toList == [true, false, true] && earlier.mask.toList == [false, true, false] &&
      newer.paid == 2^85+3 && earlier.paid == 8 && newer.fee == 0 && earlier.fee == 2^96+9 && work > 0 do
    throw (IO.userError "the addressed stack changed order, a mask, or a fee")
  IO.println "PASS addressed row frame words preserve masks and both saved fees beyond 64 bits"

private def measuredRows : IO Unit := do
  let input : BinaryFractionalGuesses.Input 2 :=
    ⟨#v[#v[false, false], #v[false, false]], [], #v[one, one]⟩
  let costs : FractionalCoverRawCore.RawRow 2 :=
    #v[RawNonnegativeRational.Code.one, RawNonnegativeRational.Code.one]
  let rows := [costs, costs]
  let round : PaidVertexSampling.Runner 2 := fun _ _ tape =>
    match tape with
    | [] => (none, 17)
    | bit :: rest => (some ⟨#v[bit, !bit], rest, 7⟩, 11)
  let original := PaidVertexSampling.chooseRowsWithFrameStack input costs round 1 rows
  let stored := PaidVertexSampling.chooseRowsWithAddressedFrames input costs round 1 rows
  let tape := [false, true, true, false]
  let some (actual, work) := stored tape |
    throw (IO.userError "successful row frames did not decode")
  let some ((winner, paid), suffix) := actual.1.1 |
    throw (IO.userError "addressed rows lost their successful result")
  let some ((reference, oldPaid), oldSuffix) := (original tape).1.1 |
    throw (IO.userError "the original rows did not complete")
  let actualMask := (ChargedCutSelection.result (winner, paid)).map Vector.toList
  let oldMask := (ChargedCutSelection.result (reference, oldPaid)).map Vector.toList
  unless actualMask == oldMask && suffix == [true, false] && oldSuffix == suffix &&
      paid == oldPaid && actual.1.2 == (original tape).1.2 && actual.2 == (original tape).2 && work > 0 do
    throw (IO.userError "the addressed rows changed the winner, unread tape, or earlier charge")
  IO.println "PASS reached row frames preserve the selected mask, exact unread tape, and original charges"
  for short in [[], [true]] do
    let some (failed, kept) := stored short | throw (IO.userError "the failed row ledger was lost")
    let prior := original short
    unless failed.1.1.isNone && prior.1.1.isNone &&
        failed.1.2 == prior.1.2 && failed.2 == prior.2 && kept > 0 do
      throw (IO.userError "addressed frames changed a reached exhaustion charge")
  IO.println "PASS first-row and second-row exhaustion preserve recorded charges with physical frame readback"

def main : IO Unit := do
  transport
  measuredRows
