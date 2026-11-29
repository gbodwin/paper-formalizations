import DirectedFlowCutGap.PayloadTrieWriteProgram
import DirectedFlowCutGap.PayloadTrieEmitProgram
import DirectedFlowCutGap.PreparedPayloadTrieWrite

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

private def tape : Bits := [true,false,true,true]

private def checkRead (heap : Heap) (next root key : Bits) (answer : Option Bits) : IO Unit := do
  let input : BitState 19 := ⟨heap,next,⟨key,root,[],[]⟩,[],0,tape⟩
  let some (out,events) := evaluate PayloadTrieEmitProgram.program 80 input |
    throw (IO.userError "the same-heap read exceeded its instruction budget")
  unless out.pc == PayloadTrieEmitProgram.terminal answer && out.source == tape &&
      out.heap == heap && events == (answer.getD []).map Event.emit do
    throw (IO.userError "the same-heap read did not return the expected word")

private def trial (tree : BinaryPayloadTrie.Tree) (address payload : Bits) (old : Option Bits) : IO Nat := do
  let packed := PreparedPayloadTrie.trieInto tree PackedWordPairTable.empty
  let key := (trim address).1
  let path := PackedWordPairTable.word key packed
  let stored := PackedWordPairTable.word payload path
  let word := PackedWordPairTable.allocate (.pair stored.root stored.root) stored
  let saved : Registers Bits := ⟨path.root,packed.root,word.root,[false,false]⟩
  let outer : Frame Bits 31 := ⟨7,.r2,⟨packed.root,path.root,word.root,[]⟩⟩
  let caller : Frame Bits 31 := ⟨30,.r3,saved⟩
  let input : BitState 31 := ⟨word.heap,word.next,saved,[caller,outer],0,tape⟩
  let some (out,events) := evaluate PayloadTrieWriteProgram.program (17*key.length+7) input |
    throw (IO.userError "the addressed write exceeded its instruction budget")
  unless out.pc == 30 && out.source == tape && events == [] && out.stack == [outer] &&
      out.registers.a == saved.a && out.registers.b == saved.b && out.registers.c == saved.c &&
      out.heap.take input.heap.length == input.heap && value out.next == out.heap.length &&
      decide (out.heap.length ≤ input.heap.length+4*key.length+3) do
    throw (IO.userError "the addressed write changed an old cell, frame, register or source bit")
  checkRead out.heap out.next packed.root path.root old
  checkRead out.heap out.next out.registers.d path.root (some payload)
  return out.heap.length-input.heap.length

def main : IO Unit := do
  let legacy : BinaryPayloadStore.Store := ⟨[false,false,false,true],
    [⟨[true,false,true],[true,false,true,false]⟩,⟨[],[false]⟩]⟩
  let tree := (BinaryPayloadTrie.ofStore legacy).tree
  let a ← trial tree [true,false,true,false,false] [false,true,true,false] (some [true,false,true,false])
  IO.println s!"PASS fixed write used {a} fresh cells, restored its caller, and read back both the old and new word from one heap"
  let b ← trial tree [false,true,false] [] none
  IO.println s!"PASS fixed write used {b} fresh cells to insert an empty word at an absent path and preserved the old absent entry"
  let c ← trial tree [false,false,false] [true] (some [false])
  IO.println s!"PASS fixed write at padded zero used {c} fresh cells and preserved the unread tape and older root"
  let fast := BinaryPayloadTrie.ofStore legacy
  let boundary := [false,false,false,true,false]
  let (rejected,guardPaid) := PreparedPayloadTrieWrite.check fast boundary [false,true] tape
  unless rejected.isNone &&
      decide (guardPaid ≤ 16*(max boundary.length fast.next.length+1)+3) do
    throw (IO.userError "the empty reservation boundary reached heap preparation")
  let ((reserved,_),_) := BinaryPayloadTrie.allocate fast [true]
  let (some input,_) := PreparedPayloadTrieWrite.check reserved boundary [false,true] tape |
    throw (IO.userError "the reserved padded address failed setup")
  let some (out,events) := evaluate PayloadTrieWriteProgram.program (17*boundary.length+7) input |
    throw (IO.userError "the checked write exceeded its allowance")
  unless out.pc == 30 && out.source == tape && events == [] && out.stack == [] &&
      out.heap.take input.heap.length == input.heap do
    throw (IO.userError "the prepared caller changed the input or old heap")
  checkRead out.heap out.next input.registers.b input.registers.a none
  checkRead out.heap out.next out.registers.d input.registers.a (some [false,true])
  IO.println "PASS the paid address guard rejected the first free address and wrote there after reservation"
