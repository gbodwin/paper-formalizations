import DirectedFlowCutGap.AddressedCompactAllocation
import DirectedFlowCutGap.AddressedCachedBootstrap

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

private def query (state : BitState 244) (address : ℕ) :
    IO (AddressedExecutionReadback.Result 244) := do
  match AddressedExecutionReadback.readValue state.heap.length state .r1 address.bits with
  | some observed => pure observed
  | none => throw (IO.userError "the addressed lookup failed")

def main : IO Unit := do
  let tape := [false,true,true]
  let boot := (AddressedCachedBootstrap.start (0 : Fin 1) tape).1.physical
  let some (initial,_) := AddressedRetainedExtent.read boot |
    throw (IO.userError "the original extent could not be read")
  let base := value initial
  let cell₁ : Cell Bits := .flag true
  let expected₁ := (CachedReferenceHeap.append CachedReferenceHeap.empty cell₁).1
  let some first := AddressedCompactAllocation.append boot [] cell₁ |
    throw (IO.userError "the first compact append failed")
  let firstValue ← query first.state base
  let payload ← query firstValue.state (base+1)
  let address ← query payload.state (base+2)
  let some (next,_) := AddressedRetainedExtent.read address.state |
    throw (IO.userError "the first extent could not be read")
  unless firstValue.payload == some (AddressedCachedHeapAppend.encodeCell cell₁) &&
      payload.payload == some (expected₁.cellPrefix[1]?.getD 0).bits &&
      address.payload == some (expected₁.countPrefix[1]?.getD 0).bits &&
      value next == base+3 && first.operations > 0 do
    throw (IO.userError "the first append changed a word, count or three-slot extent")

  let cell₂ : Cell Bits := .pair [true,false,false] [false,false]
  let expected₂ := (CachedReferenceHeap.append expected₁ cell₂).1
  let some second := AddressedCompactAllocation.append address.state [true] cell₂ |
    throw (IO.userError "the second compact append failed")
  let carry ← query second.state base
  let secondValue ← query carry.state (base+3)
  let payload₂ ← query secondValue.state (base+4)
  let address₂ ← query payload₂.state (base+5)
  let oldRoot := first.state.registers.get .r1
  let oldView := {address₂.state with registers := address₂.state.registers.set .r1 oldRoot}
  let oldValue ← query oldView base
  let absent ← query oldValue.state (base+3)
  let some (final,_) := AddressedRetainedExtent.read address₂.state |
    throw (IO.userError "the final extent could not be read")
  unless carry.payload == firstValue.payload && oldValue.payload == firstValue.payload &&
      absent.payload.isNone && secondValue.payload == some (AddressedCachedHeapAppend.encodeCell cell₂) &&
      payload₂.payload == some (expected₂.cellPrefix[2]?.getD 0).bits &&
      address₂.payload == some (expected₂.countPrefix[2]?.getD 0).bits &&
      value final == base+6 && address₂.state.source == tape && second.operations > 0 do
    throw (IO.userError "the continuation changed the old root, layout, counters or tape")
  IO.println "PASS two compact addressed appends add exactly six slots, preserve the old root and tape, and read back padded cells and counters"
