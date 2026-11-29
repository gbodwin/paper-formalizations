import DirectedFlowCutGap.PayloadTrieEmitProgram
import DirectedFlowCutGap.BinaryPayloadTrieBlockMove

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal

private def writeAddress : Bits := [true,false,true,false]
private def word : Bits := [false,true,false,false,true,false]
private def tape : Bits := [true,false,true]

private def legacy : BinaryPayloadStore.Store :=
  ⟨[false,false,false,true],
    [⟨writeAddress,word⟩,⟨[true,false,true],[true]⟩,⟨[false,false],[]⟩,⟨[true,false], [false,true]⟩]⟩

private def evaluate {C : ℕ} (program : Program C) :
    ℕ → BitState C → Option (BitState C × List Event × ℕ)
  | 0,state =>
    let stopped := attempt program state
    if stopped.result.isNone then some (state,[],stopped.operations) else none
  | fuel+1,state =>
    let next := attempt program state
    match next.result with
    | none => some (state,[],next.operations)
    | some step => do
      let (out,events,cost) ← evaluate program fuel step.state
      return (out,step.events++events,next.operations+cost)

private def checkEmit (fast : BinaryPayloadTrie.Store) (address : Bits) (answer : Option Bits) : IO Unit := do
  let (input,prep) := PayloadTrieEmitProgram.prepare fast address tape
  let steps := 7*address.length+3+PayloadTrieEmitProgram.emitSteps answer
  let some (out,events,paid) := evaluate PayloadTrieEmitProgram.program steps input |
    throw (IO.userError "the addressed reader exceeded its instruction allowance")
  let width := PreparedPayloadTrie.inputSize fast.tree address
  unless out.pc == PayloadTrieEmitProgram.terminal answer && out.source == tape &&
      out.heap == input.heap && out.next == input.next && events == (answer.getD []).map Event.emit &&
      decide (prep + paid ≤ 100*width^3+completeBound 19 width width steps) do
    throw (IO.userError "the fixed lookup changed the heap, output, halt or source")

def main : IO Unit := do
  let fast := BinaryPayloadTrie.ofStore legacy
  let query := [true,false,true,false,false,false]
  unless (BinaryPayloadTrie.read fast query).1 == some word &&
      (BinaryPayloadStore.read query legacy.slots).1 == some word do
    throw (IO.userError "the trie missed a newer write to a padded alias")
  checkEmit fast query (some word)
  IO.println "PASS fixed payload lookup emitted the latest six-bit word for a padded alias and left every input bit and heap cell intact"
  checkEmit fast [] (some [])
  checkEmit fast [false,true,false] none
  IO.println "PASS fixed payload lookup distinguished a stored empty word from an absent entry"
  let boundary := [false,false,false,true,false]
  unless (BinaryPayloadTrie.write fast boundary word).1.isNone do
    throw (IO.userError "the first free address accepted a payload")
  let ((reserved,base),_) := BinaryPayloadTrie.allocate fast [true]
  let some updated := (BinaryPayloadTrie.write reserved boundary [true,false]).1 |
    throw (IO.userError "the newly reserved address rejected a payload")
  unless base == legacy.next && (BinaryPayloadTrie.read updated query).1 == some word &&
      (BinaryPayloadTrie.read updated boundary).1 == some [true,false] do
    throw (IO.userError "reservation or write changed an unrelated address")
  checkEmit updated boundary (some [true,false])
  IO.println "PASS reservation enabled the first free address, preserved the old entry and emitted the new two-bit word"
  let some moved := (BinaryPayloadTrieBlockMove.run [] [true] fast 2).1 |
    throw (IO.userError "the overlapping trie block copy failed")
  let some expected := (BinaryPayloadBlockMove.run [] [true] legacy 2).1 |
    throw (IO.userError "the overlapping reference block copy failed")
  unless (BinaryPayloadTrie.read moved [false,true]).1 == some [] &&
      (BinaryPayloadStore.read [false,true] expected.slots).1 == some [] &&
      (BinaryPayloadTrieBlockMove.run [false,true] [] fast 1).1.isNone &&
      (BinaryPayloadTrieBlockMove.run [] boundary fast 1).1.isNone do
    throw (IO.userError "the trie block copy changed overlap or failure behavior")
  IO.println "PASS overlapping block copy read the updated word and preserved missing-source and write-boundary failures"
