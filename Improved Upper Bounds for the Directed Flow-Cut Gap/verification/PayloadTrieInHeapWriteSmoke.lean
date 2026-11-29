import DirectedFlowCutGap.PayloadTrieCopyProgram
import DirectedFlowCutGap.PreparedLegacyReserveBlock
import DirectedFlowCutGap.PayloadTrieEmitProgram

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal

private def evaluate {C : ℕ} (p : Program C) :
    ℕ → BitState C → Option (BitState C × List Event)
  | 0,s => if (attempt p s).result.isNone then some (s,[]) else none
  | fuel+1,s =>
    match (attempt p s).result with
    | none => some (s,[])
    | some step => do
      let (out,events) ← evaluate p fuel step.state
      return (out,step.events++events)

private def tape : Bits := [false,true,false,false,true]

private def putWord (base : Heap) (cursor root limit : Bits) (address payload extent : Bits)
    (terminal : Fin 103) : IO (BitState 103) := do
  let key := PackedWordPairTable.word (trim address).1 ⟨base,cursor,root,0⟩
  let data := PackedWordPairTable.word payload key
  let entry := PackedWordPairTable.allocate (.pair data.root data.root) data
  let regs : Registers Bits := ⟨entry.root,root,key.root,limit⟩
  let lower : Frame Bits 103 := ⟨3,.r0,regs⟩
  let input : BitState 103 := ⟨entry.heap,entry.next,regs,[lower],1,tape⟩
  let some (out,events) := evaluate PayloadTrieCopyProgram.program
    (PayloadTrieCopyProgram.writeStepBudget address extent) input |
    throw (IO.userError "the in-heap write exceeded its allowance")
  unless out.pc == terminal && out.source == tape && out.stack == input.stack && events == [] &&
      out.heap.take input.heap.length == input.heap && value out.next == out.heap.length do
    throw (IO.userError "the in-heap write changed a caller, old cell or source bit")
  return out

private def readKey (state : BitState 103) (root address : Bits) (expected : Option Bits) : IO Unit := do
  let key := PackedWordPairTable.word (trim address).1 ⟨state.heap,state.next,root,0⟩
  let input : BitState 19 := ⟨key.heap,key.next,⟨key.root,root,[],[]⟩,[],0,tape⟩
  let some (out,events) := evaluate PayloadTrieEmitProgram.program (7*address.length+80) input |
    throw (IO.userError "the trie read exceeded its allowance")
  unless out.pc == PayloadTrieEmitProgram.terminal expected &&
      events == (expected.getD []).map Event.emit && out.source == tape do
    throw (IO.userError "the in-heap write left an unexpected payload")

def main : IO Unit := do
  let base : Bits := [false,false,true,false]
  let payload : Bits := [true,false,false]
  let legacy : BinaryPayloadStore.Store := ⟨base,[⟨[],payload⟩]⟩
  let heap := (PreparedLegacyReserveBlock.prepare legacy [] tape 1).1
  let some (reserved,events) := evaluate PayloadTrieReserveBlockProgram.program
    (PreparedLegacyReserveBlock.stepBound legacy [] 1) heap |
    throw (IO.userError "reserve-and-copy did not produce the heap for the write")
  unless reserved.pc == 131 && reserved.source == tape && events == [] do
    throw (IO.userError "the reserve-and-copy did not finish")
  let extent : Bits := [true,false,true]
  let written ← putWord reserved.heap reserved.next reserved.registers.b reserved.registers.d
    base [] extent 102
  readKey written written.registers.d base (some [])
  readKey written reserved.registers.b base (some payload)
  IO.println "PASS a direct in-heap write reused the reserve-and-copy output, preserved the earlier root and wrote an empty word"
  let rejected ← putWord written.heap written.next written.registers.d reserved.registers.d
    [true,false,true,false,false] [false] extent 11
  readKey rejected written.registers.d base (some [])
  IO.println "PASS the same new extent rejects a direct write at the first free address"
