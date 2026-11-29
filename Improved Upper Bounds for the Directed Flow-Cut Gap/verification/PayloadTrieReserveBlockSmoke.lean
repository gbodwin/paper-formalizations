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

private def tape : Bits := [false,true,true,false]

private def prepare (s : BinaryPayloadTrie.Store) (a count : Bits) : BitState 240 :=
  let rows := PackedWordPairTable.construct
    (PreparedPayloadTrieBlock.makeSchedule a s.next (value count)).1
  let trie := PreparedPayloadTrie.trieInto s.tree rows
  let extent := PackedWordPairTable.word s.next trie
  let size := PackedWordPairTable.word count extent
  let regs : Registers Bits := ⟨extent.root,size.root,rows.root,trie.root⟩
  let frame : Frame Bits 240 := ⟨88,.r2,regs⟩
  ⟨size.heap,size.next,regs,[frame],0,tape⟩

private def checkExtent (out : BitState 240) (root expected : Bits) : IO Unit := do
  let read : BitState 5 := ⟨out.heap,out.next,⟨root,[],[],[]⟩,[],0,tape⟩
  let some (final,events) := evaluate HeapWordEmit.program (4*expected.length+1) read |
    throw (IO.userError "the extent emitter exceeded its allowance")
  unless final.pc == 4 && events == expected.map Event.emit && final.source == tape do
    throw (IO.userError "the saved extent word disagrees with its exact literal bytes")

private def checkWord (out : BitState 240) (root address : Bits) (expected : Option Bits) : IO Unit := do
  let slot := PackedWordPairTable.word (trim address).1 ⟨out.heap,out.next,root,0⟩
  let read : BitState 19 := ⟨slot.heap,slot.next,⟨slot.root,root,[],[]⟩,[],0,tape⟩
  let some (final,events) := evaluate PayloadTrieEmitProgram.program (7*address.length+64) read |
    throw (IO.userError "reading the reserved range exceeded its allowance")
  unless final.pc == PayloadTrieEmitProgram.terminal expected &&
      events == (expected.getD []).map Event.emit && final.source == tape do
    throw (IO.userError "reading the reserved range produced an unexpected payload")

private def trial (s : BinaryPayloadTrie.Store) (a count : Bits) (terminal : Fin 240) :
    IO (BitState 240 × BitState 240) := do
  let initial := prepare s a count
  let steps := PayloadTrieReserveBlockProgram.stepBudget s a count
  let some (out,events) := evaluate PayloadTrieReserveBlockProgram.program steps initial |
    throw (IO.userError "the combined reserve and copy exceeded its instruction allowance")
  unless out.pc == terminal && events == [] && out.source == tape && initial.stack == out.stack &&
      out.heap.take initial.heap.length == initial.heap && value out.next == out.heap.length &&
      decide (out.heap.length ≤ initial.heap.length+PayloadTrieReserveBlockProgram.cellBudget s a count) do
    throw (IO.userError "reserve and copy changed the old heap, caller or input tape")
  checkExtent out initial.registers.a s.next
  checkExtent out out.registers.d (addCanonical s.next count).1
  return (initial,out)

def main : IO Unit := do
  let first : Bits := [true,false,true,false]
  let second : Bits := []
  let base : Bits := [false,false,true,false,false]
  let legacy : BinaryPayloadStore.Store := ⟨base,[⟨[],first⟩,⟨[true],second⟩]⟩
  let s := BinaryPayloadTrie.ofStore legacy
  let (original,success) ← trial s [false,false] [false,true,false] 131
  checkWord success success.registers.b base (some first)
  checkWord success success.registers.b [true,false,true] (some second)
  checkWord success original.registers.d base none
  checkWord success original.registers.d [] (some first)
  IO.println "PASS one fixed program reserves at the old padded extent and copies both words into the fresh range"
  let (before,failure) ← trial s [false,true] [true] 132
  checkWord failure before.registers.d base none
  checkWord failure before.registers.d [true] (some [])
  IO.println "PASS a missing read reaches the block failure while the new extent and original trie remain readable"
  let (zero,done) ← trial s base [false,false] 131
  unless done.registers.b == zero.registers.d do
    throw (IO.userError "a zero-count block changed the trie")
  IO.println "PASS a zero-count reserve and copy keeps the original trie and the exact old base word"
  let carry : Bits := List.replicate 31 true
  let large : BinaryPayloadStore.Store := ⟨carry,[⟨[],[true]⟩]⟩
  let (_,wide) ← trial (BinaryPayloadTrie.ofStore large) [] [true] 131
  checkWord wide wide.registers.b carry (some [true])
  IO.println "PASS logical reserve carries from 31 to 32 bits before the actual write at the old extent"
  let (packed,paid) := PreparedLegacyReserveBlock.prepare legacy [] tape 2
  let some (joined,events) := evaluate PayloadTrieReserveBlockProgram.program
    (PreparedLegacyReserveBlock.stepBound legacy [] 2) packed |
    throw (IO.userError "the paid legacy reserve entry exceeded its allowance")
  unless joined.pc == 131 && joined.source == tape && events == [] && joined.stack == [] &&
      joined.heap.take packed.heap.length == packed.heap &&
      decide (paid ≤ PreparedLegacyReserveBlock.prepareBudget legacy [] 2) &&
      decide (joined.heap.length ≤ packed.heap.length+PreparedLegacyReserveBlock.appendBound legacy [] 2) do
    throw (IO.userError "the paid legacy preparation or fixed run exceeded the checked bound")
  checkWord joined joined.registers.b base (some first)
  checkWord joined joined.registers.b [true,false,true] (some [])
  checkExtent joined packed.registers.a base
  checkExtent joined joined.registers.d [false,true,true]
  IO.println "PASS measured legacy conversion and count preparation feed the same fixed reserve-and-copy run"
