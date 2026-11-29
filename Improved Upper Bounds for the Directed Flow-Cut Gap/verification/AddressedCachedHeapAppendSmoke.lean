import DirectedFlowCutGap.AddressedCachedHeapAppend
import DirectedFlowCutGap.PayloadTrieEmitProgram

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedCachedHeapAppend (Sources encodeCell decodeCell)

private def evaluate {C : ℕ} (p : Program C) :
    ℕ → BitState C → Option (BitState C × List Event)
  | 0,s => if (attempt p s).result.isNone then some (s,[]) else none
  | fuel+1,s =>
    match (attempt p s).result with
    | none => some (s,[])
    | some step => do
      let (out,events) ← evaluate p fuel step.state
      return (out,step.events++events)

private def tape : Bits := [false,true,true,false,true]
private def bases : Sources := ⟨[],(8 : ℕ).bits,(16 : ℕ).bits⟩

private def slots (s : CachedReferenceHeap.Store) : List BinaryPayloadStore.Slot :=
  let cells := s.cells.toList.zipIdx |>.map fun (c,i) => ⟨i.bits,encodeCell c⟩
  let payload := s.cellPrefix.toList.zipIdx |>.map fun (n,i) => ⟨(8+i).bits,n.bits⟩
  let addresses := s.countPrefix.toList.zipIdx |>.map fun (n,i) => ⟨(16+i).bits,n.bits⟩
  cells++payload++addresses

private def word (s : BitState 244) (root : Bits) (address : ℕ) : IO (Option Bits) := do
  let key := PackedWordPairTable.word address.bits ⟨s.heap,s.next,root,0⟩
  let input : BitState 19 := ⟨key.heap,key.next,⟨key.root,root,[],[]⟩,[],0,tape⟩
  let some (out,events) := evaluate PayloadTrieEmitProgram.program (7*address.size+512) input |
    throw (IO.userError "cache trie read exceeded its allowance")
  unless out.source == tape do
    throw (IO.userError "cache trie lookup consumed tape")
  if out.pc == PayloadTrieEmitProgram.terminal none then
    unless events == [] do throw (IO.userError "a missing word emitted data")
    return none
  let payload := events.filterMap fun e => match e with
    | .emit bit => some bit
    | .request _ => none
  unless out.pc == PayloadTrieEmitProgram.terminal (some payload) && payload.map Event.emit == events do
    throw (IO.userError "cache trie lookup ended with unexpected events")
  return some payload

private def checkArray (s : BitState 244) (base : ℕ) (values : Array Bits) : IO Unit := do
  unless (← word s s.registers.b base) == some values.size.bits &&
      (← word s s.registers.b (base+1)) == some values.size.bits do
    throw (IO.userError "cache array headers disagree with the reference")
  for (expected,i) in values.toList.zipIdx do
    unless (← word s s.registers.b (base+2+i)) == some expected do
      throw (IO.userError s!"cache array word at {base+2+i} differs from the reference")

private def trial (cached : CachedReferenceHeap.Store) (next : Cell Bits) (old : BinaryPayloadStore.Store)
    (terminal : Fin 244) : IO (BitState 244 × BitState 244) := do
  let (input,fee) := AddressedCachedHeapAppend.prepare cached next bases old tape
  let (parts,partFee) := AddressedCachedHeapAppend.parts cached next bases
  let steps := PreparedPayloadTrieArrayBatch.instructionBound old.next parts
  let cells := PreparedPayloadTrieArrayBatch.cellBound old.next parts
  let some (out,events) := evaluate PayloadTrieReserveCommandProgram.program steps input |
    throw (IO.userError "cache batch exceeded its instruction allowance")
  unless out.pc == terminal && events == [] && out.source == tape && out.stack == [] &&
      out.heap.take input.heap.length == input.heap && value out.next == out.heap.length &&
      out.heap.length ≤ input.heap.length+cells &&
      fee ≤ partFee+PreparedPayloadTrieArrayBatch.prepareBound old parts+12 do
    throw (IO.userError "cache batch or preparation does not match its bound and output frame")
  let extent : BitState 5 := ⟨out.heap,out.next,⟨out.registers.d,[],[],[]⟩,[],0,tape⟩
  let bits := (value old.next+3*cached.cells.size+11).bits
  let some (final,printed) := evaluate HeapWordEmit.program (4*bits.length+1) extent |
    throw (IO.userError "cache extent read exceeded its allowance")
  unless final.pc == 4 && printed == bits.map Event.emit && final.source == tape do
    throw (IO.userError "cache append returned the wrong new extent")
  return (input,out)

def main : IO Unit := do
  let cached := CachedReferenceHeap.ofList [.nil,.flag true]
  let added : Cell Bits := .pair [false,true,false] [true,false,false,false]
  let base : Bits := [false,false,false,false,false,true,false,false]
  let original : BinaryPayloadStore.Store := ⟨base,slots cached⟩
  let (input,out) ← trial cached added original 137
  let expected := (CachedReferenceHeap.append cached added).1
  checkArray out 32 (expected.cells.map encodeCell)
  checkArray out 37 (expected.cellPrefix.map Nat.bits)
  checkArray out 43 (expected.countPrefix.map Nat.bits)
  unless (← word out input.registers.d 32) == none &&
      (← word out input.registers.d 1) == some (encodeCell (.flag true)) &&
      (← word out out.registers.b 36).bind decodeCell == some added do
    throw (IO.userError "cache append damaged its old root or lost reference padding")
  IO.println "PASS one paid addressed cache append fills all three arrays and preserves the old root and literal padded pointers"
  let empty := CachedReferenceHeap.empty
  let (_,first) ← trial empty (.flag false) ⟨base,slots empty⟩ 137
  let expected := (CachedReferenceHeap.append empty (.flag false)).1
  checkArray first 32 (expected.cells.map encodeCell)
  checkArray first 35 (expected.cellPrefix.map Nat.bits)
  checkArray first 39 (expected.countPrefix.map Nat.bits)
  IO.println "PASS the first append moves both singleton counters and writes the first cache cell"
  let late := {original with slots := original.slots.filter fun slot => value slot.address != 17}
  let (before,failure) ← trial cached added late 138
  unless (← word failure before.registers.d 1) == some (encodeCell (.flag true)) &&
      (← word failure before.registers.d 17) == none && failure.heap.length > before.heap.length do
    throw (IO.userError "late cache failure damaged the old root or lost earlier work")
  IO.println "PASS a missing word in the last counter array retains the original root and earlier appends"
