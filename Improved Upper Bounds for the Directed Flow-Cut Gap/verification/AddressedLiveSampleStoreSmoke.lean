import DirectedFlowCutGap.AddressedLiveSampleLoad

open DirectedFlowCutGap BinaryArithmetic
open AddressedLiveSampleStore (Arena start save)
open AddressedLiveSampleLoad (load)
open AddressedSampleFrameCodec (Frame)

private def feesMatch (before after : Frame 2) : Bool :=
  before.selectedFee == after.selectedFee && before.sampleFee == after.sampleFee &&
    before.measuredWork == after.measuredWork

private def retainedPrefix (before after : Arena) : Bool :=
  after.memory.heap.take before.memory.heap.length == before.memory.heap &&
    after.memory.heap.length > before.memory.heap.length &&
    after.limit == before.limit && after.limitWidth == before.limitWidth

def main : IO Unit := do
  let root := (start (2 : ℕ).bits).1
  let tape : Bits := [true,false,true,false]
  let cut : Frame 2 := ⟨.cut #v[false,true],2^67+3,2^70+5,2^72+7⟩
  let witness : Frame 2 := ⟨.infeasible (0,1),13,15,17⟩
  let first := save root [false,false] cut tape
  let some one := first.1 | throw (IO.userError "the first live sample write was rejected")
  let second := save one [true,false] witness tape
  let some two := second.1 | throw (IO.userError "the second live sample write was rejected")
  unless retainedPrefix root one && retainedPrefix one two && first.2 > 0 && second.2 > 0 do
    throw (IO.userError "successive live sample writes did not retain their physical prefix and extent")
  IO.println "PASS two addressed sample writes extend the same live heap and keep its reserved extent"
  let latest := load 2 two [true] tape
  let some (restoredWitness,readOne) := latest.1 | throw (IO.userError "the latest live sample did not load")
  let earlier := load 2 readOne [] tape
  let some (restoredCut,readTwo) := earlier.1 | throw (IO.userError "the earlier live sample did not load")
  let .cut mask := restoredCut.output | throw (IO.userError "the loaded cut tag changed")
  let .infeasible (s,t) := restoredWitness.output | throw (IO.userError "the loaded witness tag changed")
  unless mask.toList == [false,true] && s.val == 0 && t.val == 1 &&
      feesMatch cut restoredCut && feesMatch witness restoredWitness &&
      retainedPrefix two readOne && retainedPrefix readOne readTwo && latest.2 > 0 && earlier.2 > 0 do
    throw (IO.userError "reverse traversal changed a saved payload, fees, or heap prefix")
  IO.println "PASS reverse addressed reads restore both exact frames, retaining wide fees and the previous sample heap"
  let absent := load 2 one [true,false] tape
  let outside := save readTwo [false,true] cut tape
  unless absent.1.isNone && outside.1.isNone && absent.2 > 0 && outside.2 > 0 do
    throw (IO.userError "an earlier absent payload or an out-of-range write unexpectedly succeeded")
  IO.println "PASS old-root absence and out-of-range write preserve rejection with recorded work"
