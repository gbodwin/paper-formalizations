import DirectedFlowCutGap.AddressedSampleLookupProgram

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation
open AddressedLiveSampleStore (Arena start save saveWord)
open AddressedSampleLookupProgram

private def checkWord (arena : Arena) (first offset tape : Bits) (wanted : Option Bits) : IO Unit := do
  let read := readWord arena first offset tape
  let some (answer,out) := read.1 | throw (IO.userError "machine lookup did not finish")
  unless answer == wanted && out.payloadTotal == arena.payloadTotal &&
      value out.memory.next == out.memory.heap.length && out.memory.root == arena.memory.root &&
      decide (out.memory.heap.take arena.memory.heap.length = arena.memory.heap) && read.2 > 0 do
    throw (IO.userError "wrong indexed payload, charge, or shared arena")

def main : IO Unit := do
  let initial := (start (16 : Nat).bits).1
  let payload := [false,true,false,true]
  let some ordinary := (saveWord initial [true,true] (payload,0) []).1 |
    throw (IO.userError "could not save the ordinary key")
  let some arena := (saveWord ordinary [] ([],0) []).1 |
    throw (IO.userError "could not save the empty word")
  let tape := [true,false,true]
  checkWord arena [true,false,false] [false,true,false] tape (some payload)
  IO.println "PASS paid same-heap lookup reads the padded sum 1 + 2"
  checkWord arena [false,false] [] tape (some [])
  IO.println "PASS a present empty payload is returned at sum zero"
  checkWord arena [true,true] [false,true] tape none
  IO.println "PASS an absent key returns a completed lookup with no payload"
  let frame : AddressedSampleFrameCodec.Frame 2 := ⟨.cut #v[true,false],3,7,11⟩
  let some framed := (save arena (7 : Nat).bits frame tape).1 |
    throw (IO.userError "could not save the framed sample")
  let found := readFrame 2 framed (3 : Nat).bits (4 : Nat).bits tape
  let some (decoded,out) := found.1 | throw (IO.userError "machine lookup did not decode the sample")
  let .cut mask := decoded.output | throw (IO.userError "machine lookup changed cut output")
  unless mask.toList == [true,false] && decoded.selectedFee == 3 &&
      decoded.sampleFee == 7 && decoded.measuredWork == 11 &&
      out.payloadTotal == framed.payloadTotal && out.memory.root == framed.memory.root &&
      decide (out.memory.heap.take framed.memory.heap.length = framed.memory.heap) && found.2 > 0 do
    throw (IO.userError "machine lookup changed frame contents or the previous heap")
  IO.println "PASS summed key 3 + 4 decodes the live cut, all three stored fees and the same heap prefix"
