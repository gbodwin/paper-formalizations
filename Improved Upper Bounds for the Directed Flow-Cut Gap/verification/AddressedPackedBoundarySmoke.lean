import DirectedFlowCutGap.AddressedGuardedRun
import DirectedFlowCutGap.AddressedPackedMask
import DirectedFlowCutGap.AddressedPackedStateImport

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
  let some (loaded,paid) := AddressedPackedStateImport.load packed |
    throw (IO.userError "the addressed heap did not load the packed input")
  let mask := AddressedPackedMask.read 1 loaded
  let some (bits,suffix) := mask.1 | throw (IO.userError "the addressed mask could not be read")
  unless loaded.next == next && loaded.registers.d == root && bits.toList == [true] &&
      suffix == tape && paid > 0 && mask.2 > 0 do
    throw (IO.userError "the packed import or mask read changed a reference, tape or charge")
  IO.println "PASS the addressed import and terminal mask reader preserve padded words and unread tape"
  let accepted := AddressedGuardedRun.execute program 2 loaded
  let some terminal := accepted.1 | throw (IO.userError "the addressed run rejected a supplied random bit")
  let short := {loaded with physical := {loaded.physical with source := []}}
  let rejected := AddressedGuardedRun.execute program 2 short
  unless terminal.registers.b == one && terminal.physical.source == [false,true] && accepted.2 > 0 &&
      rejected.1.isNone && rejected.2 > 0 do
    throw (IO.userError "the addressed run lost a padded field, tape suffix, or literal-tape rejection")
  IO.println "PASS the addressed field and request read the same heap and reject a missing literal bit"
