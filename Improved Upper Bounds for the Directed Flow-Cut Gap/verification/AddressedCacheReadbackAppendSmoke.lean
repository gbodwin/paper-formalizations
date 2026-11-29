import DirectedFlowCutGap.AddressedCachedHeapAppendReadback

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation

private def tape : Bits := [false,true,false,true,true]

private def run (state : BitState 244) : IO (BitState 244) := do
  let some out := AddressedExecutionReadback.execute PayloadTrieReserveCommandProgram.program 20000 state |
    throw (IO.userError "the addressed append did not reach a terminal")
  unless out.state.pc == 137 && out.state.source == tape && out.events == [] &&
      out.state.heap.take state.heap.length == state.heap do
    throw (IO.userError "the addressed append failed or altered the entering heap or tape")
  return out.state

private def atWord (state : BitState 244) (root : Bits) (key : ℕ) : IO (Option Bits) := do
  let view := {state with registers := state.registers.set .r1 root}
  let address := key.bits++[false,false]
  let some got := AddressedExecutionReadback.readValue 64 view .r1 address |
    throw (IO.userError "the live heap read did not reach a terminal")
  unless got.state.heap.take state.heap.length == state.heap && got.state.source == tape do
    throw (IO.userError "the live heap reader broke its heap or tape invariants")
  return got.payload

def main : IO Unit := do
  let firstCell : Cell Bits := .flag true
  let finalCell : Cell Bits := .pair [true,false,false] [false,true,false,false]
  let empty := CachedReferenceHeap.empty
  let original : Bits := [false,false,false,false,false,true,false]
  let legacy : BinaryPayloadStore.Store := ⟨original,[⟨(8 : ℕ).bits,[]⟩,⟨(16 : ℕ).bits,[]⟩]⟩
  let bases : AddressedCachedHeapAppend.Sources := ⟨[],(8 : ℕ).bits,(16 : ℕ).bits⟩
  let first ← run (AddressedCachedHeapAppend.prepare empty firstCell bases legacy tape).1
  let some actual := AddressedCachedHeapAppendReadback.prepare first.heap.length first original (43 : ℕ).bits finalCell |
    throw (IO.userError "the first cache does not feed its own addressed metadata")
  unless actual.state.registers.a == first.registers.d &&
      actual.state.registers.d == first.registers.b &&
      actual.state.heap.take first.heap.length == first.heap do
    throw (IO.userError "the preparation lost the exact previous root or extent")
  let last ← run actual.state
  let expected := (CachedReferenceHeap.append (CachedReferenceHeap.append empty firstCell).1 finalCell).1
  unless (← atWord last last.registers.b 43) == some (2 : ℕ).bits &&
      (← atWord last last.registers.b 45) == some (AddressedCachedHeapAppend.encodeCell firstCell) &&
      (← atWord last last.registers.b 46) == some (AddressedCachedHeapAppend.encodeCell finalCell) &&
      (← atWord last last.registers.b 51) == some expected.cellPrefix[2]!.bits &&
      (← atWord last last.registers.b 56) == some expected.countPrefix[2]!.bits &&
      (← atWord last first.registers.b 46) == none do
    throw (IO.userError "the read-backed append disagrees with the reference or changes the older root")
  IO.println "PASS an executable reads the prior header and counters, computes both new counters and stages the second actual append"
  unless (AddressedCachedHeapAppendReadback.prepare 64 first (3 : ℕ).bits (43 : ℕ).bits finalCell).isNone do
    throw (IO.userError "a missing live cache header was accepted")
  unless (AddressedCachedHeapAppendReadback.prepare 0 first original (43 : ℕ).bits finalCell).isNone do
    throw (IO.userError "the read-backed entry accepted an insufficient observation limit")
  IO.println "PASS a missing cache header and an insufficient read width both reject the executable preparation"
