import DirectedFlowCutGap.AddressedCachedHeapContinuation
import DirectedFlowCutGap.AddressedPayloadObservation

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal

private def runQuiet {C : ℕ} (program : Program C) : ℕ → BitState C → Option (BitState C)
  | 0,s => if (attempt program s).result.isNone then some s else none
  | fuel+1,s =>
    match (attempt program s).result with
    | none => some s
    | some step => if step.events.isEmpty then runQuiet program fuel step.state else none

private def tape : Bits := [true,false,true,false]

private def read (s : BitState 244) (root : Bits) (label : ℕ) (expected : Option Bits) : IO Unit := do
  let view := {s with registers := s.registers.set .r1 root}
  let address := label.bits++[false,false]
  let (input,paid) := AddressedPayloadObservation.prepare view .r1 address
  let limit := AddressedPayloadObservation.heapLimit view address
  unless input.heap.take s.heap.length == s.heap && input.registers.b == root &&
      paid ≤ 64*limit^3+8*address.length+13 do
    throw (IO.userError "read preparation changed the current heap or represented root")
  let rec visit : ℕ → BitState 19 → List Event → Option (BitState 19 × List Event)
    | 0,_,_ => none
    | gas+1,s,events =>
      match (attempt PayloadTrieEmitProgram.program s).result with
      | none => some (s,events)
      | some record => visit gas record.state (events++record.events)
  let some (out,observed) := visit (7*label.size+128) input [] |
    throw (IO.userError "cache read exceeded its allowance")
  unless out.pc == PayloadTrieEmitProgram.terminal expected &&
      observed == (expected.getD []).map Event.emit && out.source == tape &&
      out.heap == input.heap && out.next == input.next do
    throw (IO.userError s!"cache continuation has a wrong word at {label}")

def main : IO Unit := do
  let firstCell : Cell Bits := .flag true
  let secondCell : Cell Bits := .pair [true,false,false] [false,true,false,false]
  let empty := CachedReferenceHeap.empty
  let initialBase : Bits := [false,false,false,false,false,true,false]
  let data : BinaryPayloadStore.Store := ⟨initialBase,[⟨(8 : ℕ).bits,[]⟩,⟨(16 : ℕ).bits,[]⟩]⟩
  let firstSources : AddressedCachedHeapAppend.Sources := ⟨[],(8 : ℕ).bits,(16 : ℕ).bits⟩
  let firstPart := (AddressedCachedHeapAppend.parts empty firstCell firstSources).1
  let input := (AddressedCachedHeapAppend.prepare empty firstCell firstSources data tape).1
  let prog := PayloadTrieReserveCommandProgram.program
  let some first := runQuiet prog (PreparedPayloadTrieArrayBatch.instructionBound initialBase firstPart) input |
    throw (IO.userError "first append exceeded its allowance")
  unless first.pc == 137 && first.source == tape do
    throw (IO.userError "first append failed or altered the source tape")
  let oldCache := (CachedReferenceHeap.append empty firstCell).1
  let source := AddressedCachedHeapAppend.sourcesAt oldCache initialBase
  let extent := (43 : ℕ).bits
  let newPart := (AddressedCachedHeapAppend.parts oldCache secondCell source).1
  let script := PreparedPayloadTrieArrayBatch.generate extent newPart
  let continued := (AddressedCachedHeapContinuation.prepare first extent oldCache secondCell source).1
  unless continued.heap.take first.heap.length == first.heap &&
      continued.registers.a == first.registers.d && continued.registers.d == first.registers.b &&
      continued.source == tape && continued.heap.length ≤ first.heap.length+AddressedArrayContinuation.cells script do
    throw (IO.userError "the continuation repacked or lost the existing tree and extent")
  let fuel := PreparedPayloadTrieArrayBatch.instructionBound extent newPart
  let some last := runQuiet prog fuel continued |
    throw (IO.userError "second append exceeded its allowance")
  unless last.pc == 137 && last.heap.take first.heap.length == first.heap &&
      last.source == tape && last.stack == first.stack do
    throw (IO.userError "second append failed or changed an old cell, frame or tape")
  let expected (cell : Cell Bits) := some (AddressedCachedHeapAppend.encodeCell cell)
  read last first.registers.b 34 (expected firstCell)
  read last first.registers.b 43 none
  read last last.registers.b 34 (expected firstCell)
  read last last.registers.b 45 (expected firstCell)
  read last last.registers.b 46 (expected secondCell)
  let after := (CachedReferenceHeap.append oldCache secondCell).1
  read last last.registers.b 51 (some after.cellPrefix[2]!.bits)
  read last last.registers.b 56 (some after.countPrefix[2]!.bits)
  IO.println "PASS a second cache append reuses the previous physical trie and extent and reads exact old and new cache contents on the same heap"
  read last last.registers.b 8 (some [])
  read last last.registers.b 1 none
  IO.println "PASS a live-heap reader normalizes padded query keys and distinguishes stored empty counter bits from a missing word"
