import DirectedFlowCutGap.AddressedSavedFrameStream

open DirectedFlowCutGap BinaryArithmetic
open AddressedLiveSampleStore (start save)
open AddressedSampleFrameCodec (Frame)
open AddressedSavedFrameStream (readFrames)

def main : IO Unit := do
  let tape := [true,false,true,false]
  let initial := (start (16 : Nat).bits).1
  let first : Frame 3 := ⟨.cut #v[false,true,false],7,11,19⟩
  let remaining : Frame 3 := ⟨.infeasible (0,2),31,57,109⟩
  let some one := (save initial (1 : Nat).bits first tape).1 |
    throw (IO.userError "could not save first frame")
  let some arena := (save one [] remaining tape).1 |
    throw (IO.userError "could not save the second frame")
  let cursor := (2 : Nat).bits
  let read := readFrames 3 arena cursor tape
  let some ([a,b],after) := read.1 | throw (IO.userError "did not restore both frames")
  let .cut mask := a.output | throw (IO.userError "the first frame was not the cut")
  let .infeasible endpoints := b.output | throw (IO.userError "the second frame lost the obstruction")
  unless mask.toList == [false,true,false] && endpoints == (0,2) &&
      a.selectedFee == 7 && a.sampleFee == 11 && a.measuredWork == 19 &&
      b.selectedFee == 31 && b.sampleFee == 57 && b.measuredWork == 109 &&
      after.payloadTotal == arena.payloadTotal && after.memory.root == arena.memory.root &&
      decide (after.memory.heap.take arena.memory.heap.length = arena.memory.heap) && read.2 > 0 do
    throw (IO.userError "wrong restored frame, shared heap or charge")
  IO.println "PASS full fixed playback and streamed decode restore both frames, all fees and the shared heap"
  let missed := readFrames 3 one cursor tape
  unless missed.1.isNone && missed.2 > 0 do throw (IO.userError "the missing frame was accepted")
  IO.println "PASS a missing later payload returns failure with recorded work"
  let some (zero,unchanged) := (readFrames 3 arena [] tape).1 |
    throw (IO.userError "the empty frame list did not finish")
  unless zero.isEmpty && unchanged.payloadTotal == arena.payloadTotal do
    throw (IO.userError "the empty frame list changed the store")
  IO.println "PASS the canonical zero cursor restores no frames"
