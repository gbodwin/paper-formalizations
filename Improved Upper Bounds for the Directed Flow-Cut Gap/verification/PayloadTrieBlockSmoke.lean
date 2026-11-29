import DirectedFlowCutGap.PreparedPayloadTrieBlock
import DirectedFlowCutGap.PayloadTrieEmitProgram

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal

private def evaluate {C : ℕ} (p : Program C) :
    ℕ → BitState C → Option (BitState C × List Event)
  | 0,s => if (attempt p s).result.isNone then some (s,[]) else none
  | fuel+1,s =>
    match (attempt p s).result with
    | none => some (s,[])
    | some part => do
      let (out,events) ← evaluate p fuel part.state
      return (out,part.events++events)

private def tape : Bits := [false,true,true,false,true]

private def readKey (out : BitState 119) (root address : Bits) (expected : Option Bits) : IO Unit := do
  let slot := PackedWordPairTable.word (trim address).1 ⟨out.heap,out.next,root,0⟩
  let entry : BitState 19 := ⟨slot.heap,slot.next,⟨slot.root,root,[],[]⟩,[],0,tape⟩
  let some (final,events) := evaluate PayloadTrieEmitProgram.program 100 entry |
    throw (IO.userError "reading back the block copy exceeded its allowance")
  unless final.pc == PayloadTrieEmitProgram.terminal expected &&
      events == (expected.getD []).map Event.emit && final.source == tape do
    throw (IO.userError "the block copy gave an unexpected word")

private def runBlock (s : BinaryPayloadTrie.Store) (a b : Bits) (count : ℕ)
    (terminal : Fin 119) : IO (BitState 119 × BitState 119) := do
  let input := (PreparedPayloadTrieBlock.prepare s a b tape count).1
  let frame : Frame Bits 119 := ⟨77,.r2,input.registers⟩
  let original := {input with stack := [frame]}
  let width := PreparedPayloadTrieBlock.keyWidth s a b count
  let some (out,events) := evaluate PayloadTrieBlockProgram.program (count*(56*width+51)+1) original |
    throw (IO.userError "the block exceeded its instruction allowance")
  unless out.pc == terminal && events == [] && out.source == tape && out.stack == original.stack &&
      out.heap.take original.heap.length == original.heap && value out.next == out.heap.length &&
      decide (out.heap.length ≤ original.heap.length+count*(6*width+7)) do
    throw (IO.userError "the block changed the old heap, stack or unread tape")
  let legacy := (BinaryPayloadTrieBlockMove.run a b s count).1
  unless legacy.isSome == (terminal == 10) do
    throw (IO.userError "the block stop disagrees with the reference")
  return (original,out)

def main : IO Unit := do
  let a : Bits := [false,false]
  let b : Bits := [true,false,false]
  let c : Bits := [false,true]
  let last : Bits := [true,true]
  let boundary : Bits := [false,false,true]
  let first : Bits := [true,false,true,false]
  let second : Bits := [false,true]
  let old : BinaryPayloadStore.Store := ⟨boundary,[⟨[],first⟩,⟨[true],second⟩]⟩
  let s := BinaryPayloadTrie.ofStore old
  let (emptyOut,emptyResult) ← runBlock s boundary boundary 0 10
  unless emptyResult.heap == emptyOut.heap && emptyResult.registers.b == emptyOut.registers.b do
    throw (IO.userError "an empty block attempted a transfer")
  IO.println "PASS a zero-count block returned the original root and heap without checking either address"
  let (before,after) ← runBlock s a b 3 10
  for address in [b,c,last] do
    readKey after after.registers.b address (some first)
  readKey after before.registers.b b (some second)
  readKey after before.registers.b c none
  IO.println "PASS three overlapping copies read the preceding writes and left the original root and payloads readable"
  let (missingBefore,missingAfter) ← runBlock s b a 2 11
  readKey missingAfter missingBefore.registers.b a (some first)
  IO.println "PASS a later missing source stops an already-started block and leaves the input trie readable"
  let (outsideBefore,outsideAfter) ← runBlock s a last 2 11
  readKey outsideAfter outsideBefore.registers.b last none
  IO.println "PASS a later destination at the first free address stops the block with its tape and caller intact"
