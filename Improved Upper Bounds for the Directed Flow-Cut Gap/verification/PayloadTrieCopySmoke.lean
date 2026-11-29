import DirectedFlowCutGap.PayloadTrieCopyProgram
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

private def tape : Bits := [true,false,true,true]

private def pack (s : BinaryPayloadTrie.Store) (sourceAddress destinationAddress thirdAddress : Bits) :
    BitState 103 × Bits :=
  let trie := PreparedPayloadTrie.trieInto s.tree PackedWordPairTable.empty
  let first := PackedWordPairTable.word (trim sourceAddress).1 trie
  let second := PackedWordPairTable.word (trim destinationAddress).1 first
  let third := PackedWordPairTable.word (trim thirdAddress).1 second
  let limit := PackedWordPairTable.word s.next third
  let regs : Registers Bits := ⟨first.root,trie.root,second.root,limit.root⟩
  let outer : Frame Bits 103 := ⟨9,.r1,regs⟩
  (⟨limit.heap,limit.next,regs,[outer],0,tape⟩,third.root)

private def runCopy (input : BitState 103) (sourceAddress destinationAddress limit : Bits)
    (terminal : Fin 103) : IO (BitState 103) := do
  let some (out,events) := evaluate PayloadTrieCopyProgram.program
    (PayloadTrieCopyProgram.stepBudget sourceAddress destinationAddress limit) input |
    throw (IO.userError "the fixed copy exceeded its instruction budget")
  unless out.pc == terminal && out.source == input.source && events == [] && out.stack == input.stack &&
      out.heap.take input.heap.length == input.heap && value out.next == out.heap.length &&
      decide (out.heap.length ≤ input.heap.length+PayloadTrieCopyProgram.cellBudget destinationAddress limit) do
    throw (IO.userError "the fixed copy returned the wrong label, heap, caller or input tape")
  return out

private def checkRead (heap : Heap) (next root key : Bits) (answer : Option Bits) : IO Unit := do
  let input : BitState 19 := ⟨heap,next,⟨key,root,[],[]⟩,[],0,tape⟩
  let some (out,events) := evaluate PayloadTrieEmitProgram.program 80 input |
    throw (IO.userError "the same-heap read exceeded its instruction budget")
  unless out.pc == PayloadTrieEmitProgram.terminal answer && out.source == tape &&
      out.heap == heap && events == (answer.getD []).map Event.emit do
    throw (IO.userError "the copy returned an unexpected stored word")

def main : IO Unit := do
  let sourceAddress : Bits := [false,false]
  let destinationAddress : Bits := [true,false,false]
  let thirdAddress : Bits := [false,true]
  let boundary : Bits := [false,false,true,false]
  let word : Bits := [true,false,true,false]
  let oldWord : Bits := [false,true]
  let legacy : BinaryPayloadStore.Store := ⟨[false,false,true],
    [⟨[],word⟩,⟨[true],oldWord⟩,⟨[true,true],[]⟩]⟩
  let s := BinaryPayloadTrie.ofStore legacy
  let (first,third) := pack s sourceAddress destinationAddress thirdAddress
  let one ← runCopy first sourceAddress destinationAddress s.next 102
  checkRead one.heap one.next first.registers.b first.registers.c (some oldWord)
  checkRead one.heap one.next one.registers.d first.registers.c (some word)
  IO.println "PASS fixed copy used a shared heap to overwrite a padded destination and preserved the old root"
  let twoInput : BitState 103 := ⟨one.heap,one.next,
    ⟨first.registers.c,one.registers.d,third,first.registers.d⟩,one.stack,0,one.source⟩
  let two ← runCopy twoInput destinationAddress thirdAddress s.next 102
  checkRead two.heap two.next first.registers.b third none
  checkRead two.heap two.next two.registers.d third (some word)
  IO.println "PASS a second fixed copy read the first update without repacking and preserved the earlier versions"
  let emptyAddress : Bits := [true,true,false]
  let (emptyInput,_) := pack s emptyAddress thirdAddress []
  let emptyOut ← runCopy emptyInput emptyAddress thirdAddress s.next 102
  checkRead emptyOut.heap emptyOut.next emptyOut.registers.d emptyInput.registers.c (some [])
  IO.println "PASS copying an empty stored payload created a present empty destination"
  let (missingInput,_) := pack s thirdAddress boundary []
  let missingOut ← runCopy missingInput thirdAddress boundary s.next 10
  unless missingOut.heap == missingInput.heap do
    throw (IO.userError "the missing read entered destination checking")
  IO.println "PASS a missing source stops the copy before an out-of-range destination check"
  let (rejectedInput,_) := pack s sourceAddress boundary []
  let rejectedOut ← runCopy rejectedInput sourceAddress boundary s.next 11
  checkRead rejectedOut.heap rejectedOut.next rejectedInput.registers.b rejectedInput.registers.c none
  IO.println "PASS the fixed binary comparison rejects a present source copy to the first free address"
