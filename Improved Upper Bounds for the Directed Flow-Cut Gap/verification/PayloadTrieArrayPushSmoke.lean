import DirectedFlowCutGap.PreparedPayloadTrieArrayPush
import DirectedFlowCutGap.PayloadTrieEmitProgram

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open PreparedPayloadTrieArrayPush (prepare prepareBudget appendBound)
open PayloadTrieArrayPush (widthBound)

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

private def checkExtent (s : BitState 244) (register expected : Bits) : IO Unit := do
  let input : BitState 5 := ⟨s.heap,s.next,⟨register,[],[],[]⟩,[],0,tape⟩
  let some (out,events) := evaluate HeapWordEmit.program (4*expected.length+1) input |
    throw (IO.userError "extent emitter exceeded its allowance")
  unless out.pc == 4 && events == expected.map Event.emit && out.source == tape do
    throw (IO.userError "extent emitter returned the wrong literal digits")

private def checkWord (s : BitState 244) (trie key : Bits) (expected : Option Bits) : IO Unit := do
  let packed := PackedWordPairTable.word (trim key).1 ⟨s.heap,s.next,trie,0⟩
  let input : BitState 19 := ⟨packed.heap,packed.next,⟨packed.root,trie,[],[]⟩,[],0,tape⟩
  let some (out,events) := evaluate PayloadTrieEmitProgram.program (7*key.length+64) input |
    throw (IO.userError "trie read exceeded its allowance")
  unless out.pc == PayloadTrieEmitProgram.terminal expected &&
      events == (expected.getD []).map Event.emit && out.source == tape do
    throw (IO.userError s!"trie read disagrees with the expected payload at {value key}")

private def trial (legacy : BinaryPayloadStore.Store) (source : Bits) (size : ℕ) (payload : Bits)
    (pc : Fin 244) (nested : Bool) : IO (BitState 244 × BitState 244) := do
  let (base,paid) := prepare legacy source tape size payload
  let frame : Frame Bits 244 := ⟨42,.r0,base.registers⟩
  let input := if nested then {base with stack := [frame]} else base
  let width := widthBound source legacy.next size payload
  let some (out,events) :=
      evaluate PayloadTrieReserveCommandProgram.program
        (PreparedPayloadTrieArrayPush.stepBound width legacy.next.length size) input |
    throw (IO.userError "array push exceeded its allowance of fixed instructions")
  unless paid ≤ prepareBudget legacy source size payload &&
      out.heap.length ≤ input.heap.length+appendBound width legacy.next.length size &&
      out.pc == pc && out.source == tape && events == [] && out.stack == input.stack &&
      out.heap.take input.heap.length == input.heap && value out.next == out.heap.length do
    throw (IO.userError "array push disagrees with its budget, terminal state or heap frame")
  checkExtent out input.registers.a legacy.next
  checkExtent out out.registers.d (value legacy.next+size+3).bits
  return (input,out)

def main : IO Unit := do
  let old : Bits := [true,false,true,false]
  let new : Bits := [false,true,false]
  let extent : Bits := [false,false,true,false,false]
  let stale : Bits := [true,true,true]
  let legacy : BinaryPayloadStore.Store :=
    ⟨extent,[⟨[],old⟩,⟨[true],[]⟩,⟨(4 : ℕ).bits,stale⟩,⟨(17 : ℕ).bits,stale⟩]⟩
  let (input,out) ← trial legacy [false,false] 2 new 137 true
  checkWord out out.registers.b (4 : ℕ).bits (some (3 : ℕ).bits)
  checkWord out out.registers.b (5 : ℕ).bits (some (3 : ℕ).bits)
  checkWord out out.registers.b (6 : ℕ).bits (some old)
  checkWord out out.registers.b (7 : ℕ).bits (some [])
  checkWord out out.registers.b (8 : ℕ).bits (some new)
  checkWord out out.registers.b (17 : ℕ).bits (some stale)
  checkWord out input.registers.d (4 : ℕ).bits (some stale)
  checkWord out out.registers.b [] (some old)
  IO.println "PASS addressed push preserves the caller and old root, sets both headers, copies two words and appends a new payload"
  let (_,empty) ← trial ⟨[],[]⟩ [] 0 [] 137 false
  checkWord empty empty.registers.b [] (some [true])
  checkWord empty empty.registers.b [true] (some [true])
  checkWord empty empty.registers.b [false,true] (some [])
  IO.println "PASS addressed push on an empty array stores two headers and a distinguishable empty payload"
  let (original,missing) ← trial legacy [] 3 new 138 false
  checkWord missing original.registers.d [] (some old)
  checkWord missing original.registers.d (2 : ℕ).bits none
  IO.println "PASS missing old data stops the mixed command run after reservation and retains the original root"
  let wide := List.replicate 31 true
  let (_,carry) ← trial ⟨wide,[]⟩ [] 0 new 137 false
  checkWord carry carry.registers.b wide (some [true])
  checkWord carry carry.registers.b (2^31 : ℕ).bits (some [true])
  checkWord carry carry.registers.b (2^31+1 : ℕ).bits (some new)
  IO.println "PASS paid script and addressed array push carry across a 31-bit logical base"
