import DirectedFlowCutGap.AddressedSamplePayloadStore

open DirectedFlowCutGap BinaryArithmetic
open AddressedSamplePayloadStore
open AddressedSampleFrameCodec (Frame)

def main : IO Unit := do
  let root : BinaryPayloadTrie.Store := ⟨(2 : ℕ).bits,.empty⟩
  let first : Frame 2 := ⟨.cut #v[false,true],2^67+3,2^70+5,2^72+7⟩
  let second : Frame 2 := ⟨.infeasible (0,1),13,15,17⟩
  let some one := (save root [false,false] first).1 |
    throw (IO.userError "could not save first sample")
  let some both := (save one [true] second).1 |
    throw (IO.userError "could not save second sample")
  let some cut := (load 2 both []).1 | throw (IO.userError "could not restore first sample")
  let .cut flags := cut.output | throw (IO.userError "first sample tag changed")
  unless flags.toList == [false,true] && cut.selectedFee == first.selectedFee &&
      cut.sampleFee == first.sampleFee && cut.measuredWork == first.measuredWork do
    throw (IO.userError "first sample payload changed")
  IO.println "PASS a later save preserves an earlier padded key, its cut mask, and wide fee fields"
  let some witness := (load 2 both [true,false]).1 | throw (IO.userError "could not restore second sample")
  let .infeasible (s,t) := witness.output | throw (IO.userError "second sample tag changed")
  unless s.val == 0 && t.val == 1 && witness.selectedFee == second.selectedFee &&
      witness.sampleFee == second.sampleFee && witness.measuredWork == second.measuredWork do
    throw (IO.userError "second sample payload changed")
  IO.println "PASS the latest addressed sample restores the exact witness and fees"
  unless (load 2 one [true]).1.isNone && (load 2 both [false,true]).1.isNone &&
      (save both [false,true] first).1.isNone && both.next == root.next do
    throw (IO.userError "sample save or read changed the reserved address bounds")
  IO.println "PASS earlier store and out-of-range reads and writes retain their results"
