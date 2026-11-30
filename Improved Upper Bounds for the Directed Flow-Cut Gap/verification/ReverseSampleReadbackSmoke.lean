import DirectedFlowCutGap.AddressedReverseSampleReadback

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation
open AddressedLiveSampleStore (start save)
open AddressedReverseSampleReadback

def main : IO Unit := do
  let initial := (start (16 : Nat).bits).1
  let low : AddressedSampleFrameCodec.Frame 2 := ⟨.cut #v[true,false],3,7,11⟩
  let high : AddressedSampleFrameCodec.Frame 2 := ⟨.cut #v[false,true],5,9,13⟩
  let tape := [true,false,true]
  let some onlyHigh := (save initial (4 : Nat).bits high tape).1 |
    throw (IO.userError "could not save high sample")
  let some both := (save onlyHigh (3 : Nat).bits low tape).1 |
    throw (IO.userError "could not save low sample")
  let collect : List Nat → AddressedSampleFrameCodec.Frame 2 → List Nat :=
    fun seen frame => seen ++ [frame.selectedFee]
  let visited := reverseFold collect [true,true,false] tape 2 [false,true,false] both [] 17
  let some (fees,out) := visited.1 | throw (IO.userError "reverse read did not finish")
  unless fees == [5,3] && visited.2 > 17 && both.payloadTotal == out.payloadTotal &&
      both.memory.root == out.memory.root &&
      decide (out.memory.heap.take both.memory.heap.length = both.memory.heap) do
    throw (IO.userError "reverse read changed order, payload total or the protected heap")
  IO.println "PASS two frames restore in descending key order from padded index words"
  let missingFirst := reverseFold collect (4 : Nat).bits tape 2 (2 : Nat).bits onlyHigh [] 17
  let missingLater := reverseFold collect (3 : Nat).bits tape 2 (2 : Nat).bits onlyHigh [] 17
  unless missingFirst.1.isNone && missingLater.1.isNone && missingFirst.2 > 17 &&
      missingLater.2 > missingFirst.2 do
    throw (IO.userError "an absent frame lost its incurred work or visit boundary")
  IO.println "PASS a missing later frame retains the prior successful read charge"
  let empty := reverseFold collect [true,true,false] tape 0 [] both [7] 17
  let some (seed,unchanged) := empty.1 | throw (IO.userError "the empty fold failed")
  unless seed == [7] && empty.2 == 17 && unchanged.memory.heap.length == both.memory.heap.length do
    throw (IO.userError "the empty fold changed the arena or charge")
  IO.println "PASS zero reached frames preserve the seed and incur no new read work"
