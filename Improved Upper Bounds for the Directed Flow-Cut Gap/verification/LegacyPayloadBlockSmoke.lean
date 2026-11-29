import DirectedFlowCutGap.LegacyPayloadBlock
import DirectedFlowCutGap.PayloadTrieEmitProgram

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal

private def tape : Bits := [true,false,true,false,false]

private def execute {C : ℕ} (p : Program C) :
    ℕ → BitState C → Option (BitState C × ℕ × ℕ × List Event)
  | 0,s =>
    let stop := attempt p s
    if stop.result.isNone then some (s,0,stop.operations,[]) else none
  | fuel+1,s =>
    let reached := attempt p s
    match reached.result with
    | none => some (s,0,reached.operations,[])
    | some step => do
      let (out,steps,paid,events) ← execute p fuel step.state
      return (out,steps+1,reached.operations+paid,step.events++events)

private def readKey (out : BitState 119) (root address : Bits) (expected : Option Bits) : IO Unit := do
  let slot := PackedWordPairTable.word (trim address).1 ⟨out.heap,out.next,root,0⟩
  let entry : BitState 19 := ⟨slot.heap,slot.next,⟨slot.root,root,[],[]⟩,[],0,tape⟩
  let some (final,_,_,events) := execute PayloadTrieEmitProgram.program (7*address.length+64) entry |
    throw (IO.userError "legacy block readback exceeded its allowance")
  unless final.pc == PayloadTrieEmitProgram.terminal expected &&
      events == (expected.getD []).map Event.emit && final.source == tape do
    throw (IO.userError "legacy block readback disagrees with the expected word")

private def checkCopy (original : BinaryPayloadStore.Store) (a b : Bits) (count : ℕ)
    (terminal : Fin 119) : IO (BitState 119 × BitState 119) := do
  let (fast,migration) := BinaryPayloadTrie.ofStorePaid original
  unless fast.next == original.next && decide (migration ≤ 32*BinaryPayloadTrie.migrationSize original) do
    throw (IO.userError "legacy conversion changed the padded extent or exceeded its charge")
  let (initial,prep) := LegacyPayloadBlock.prepare original a b tape count
  let width := LegacyPayloadBlock.keyWidth original a b count
  let bound := LegacyPayloadBlock.heapBudget original a b count
  let some (out,steps,operations,events) :=
    execute PayloadTrieBlockProgram.program (count*(56*width+51)+1) initial |
    throw (IO.userError "the fixed block did not halt within its allowance")
  unless out.pc == terminal && out.source == tape && events == [] && out.stack == [] &&
      out.heap.take initial.heap.length == initial.heap &&
      decide (prep+operations ≤ LegacyPayloadBlock.prepareBudget original a b count+
        completeBound 119 bound bound steps) do
    throw (IO.userError "the legacy copy changed the input or exceeded its work bound")
  let legacy := (BinaryPayloadBlockMove.run a b original count).1
  unless legacy.isSome == (terminal == 10) do
    throw (IO.userError "the fixed block stop disagrees with the legacy store")
  return (initial,out)

def main : IO Unit := do
  let wideExtent : Bits := [false,false,true,false,false]
  let one : Bits := [true]
  let two : Bits := [false,true]
  let three : Bits := [true,true]
  let firstFree : Bits := [false,false,true]
  let latest : Bits := [false,true,false]
  let older : Bits := [true,true]
  let stores : BinaryPayloadStore.Store := ⟨wideExtent,
    [⟨[true,false,false],latest⟩,⟨one,older⟩,⟨firstFree,[]⟩]⟩
  let (before,after) ← checkCopy stores one two 2 10
  readKey after before.registers.b one (some latest)
  readKey after before.registers.b two none
  readKey after after.registers.b two (some latest)
  readKey after after.registers.b three (some latest)
  IO.println "PASS paid conversion retains padded aliases and the newest word through two overlapping copies"
  let (present,emptyCopy) ← checkCopy stores firstFree [] 1 10
  readKey emptyCopy present.registers.b firstFree (some [])
  readKey emptyCopy emptyCopy.registers.b [] (some [])
  IO.println "PASS legacy source observations include an empty payload at an address outside the write extent"
  let (rejected,reached) ← checkCopy stores one firstFree 1 11
  readKey reached rejected.registers.b one (some latest)
  IO.println "PASS the legacy block rejects the first free destination and retains the original root"
  let wideSource := List.replicate 100 true
  let wideNext := (addCanonical wideSource [true]).1
  let wideStore : BinaryPayloadStore.Store :=
    ⟨List.replicate 102 false++[true],[⟨wideSource,[true]⟩,⟨wideNext,[false,true]⟩]⟩
  let (_,wideOut) ← checkCopy wideStore wideSource two 2 10
  readKey wideOut wideOut.registers.b two (some [true])
  readKey wideOut wideOut.registers.b three (some [false,true])
  IO.println "PASS the paid schedule crosses the 100-to-101-bit source boundary in the fixed copy"
