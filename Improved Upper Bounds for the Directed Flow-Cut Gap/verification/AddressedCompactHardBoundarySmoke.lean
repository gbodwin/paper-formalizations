import DirectedFlowCutGap.AddressedCompactPackedImport
import DirectedFlowCutGap.AddressedCompactPackedMask

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

private def program : Program 3 := fun pc =>
  match pc.val with
  | 0 => .field .r1 .r3 false 1
  | 1 => .request .r2 2
  | _ => .halt

def main : IO Unit := do
  let one : Bits := [true,false,false]
  let root : Bits := [false,true,false]
  let next : Bits := [true,true,false]
  let tape : Bits := [true,false,true]
  let packed : BitState 3 :=
    ⟨[.nil,.flag true,.pair one [false,false]],next,⟨[],[],[],root⟩,[],0,tape⟩
  let some (loaded,paid) := AddressedCompactPackedImport.load packed |
    throw (IO.userError "the compact cache did not load the packed input")
  let read := AddressedCompactPackedMask.read 1 loaded
  let some (mask,suffix) := read.1 |
    throw (IO.userError "the compact cache did not read the actual mask")
  unless loaded.next == next && loaded.registers.d == root && loaded.base.isEmpty &&
      mask.toList == [true] && suffix == tape && paid > 0 && read.2 > 0 do
    throw (IO.userError "the compact packed import or mask reader changed a padded reference, tape or charge")
  IO.println "PASS compact packed import and terminal mask preserve padded references and the exact tape"
  let total ← match known : AddressedCompactExecution.execute program 2 loaded with
    | none => throw (IO.userError "the compact bounded controller did not finish")
    | some result => do
      let reached := AddressedCompactExecution.executeTotal program
        ⟨loaded,AddressedCompactExecution.ready_of_execute known⟩
      let some checked := reached | throw (IO.userError "the proof-erased total controller did not finish")
      unless checked.operations == result.operations && decide (checked.events=result.events) do
        throw (IO.userError "the proof-erased driver changed the bounded trace and charge")
      pure reached
  let short := {loaded with physical := {loaded.physical with source := []}}
  let absent := AddressedCompactExecution.execute program 2 short
  let accepted := AddressedGuardedRun.guard tape total
  let rejected := AddressedGuardedRun.guard [] absent
  let some terminal := accepted.1 | throw (IO.userError "the compact guard rejected a supplied literal bit")
  unless terminal.registers.b == one && terminal.physical.source == [false,true] &&
      rejected.1.isNone && rejected.2 > 0 && accepted.2 > 0 do
    throw (IO.userError "the compact controller changed the padded field, suffix or tape check")
  IO.println "PASS the fuel-free compact driver matches its bounded trace and rejects a short literal tape with its charge"
