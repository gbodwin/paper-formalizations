import DirectedFlowCutGap.CachedStateWire

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation
open CachedReferenceExecution (FastState)

private def code : Program 7 := fun i =>
  match i.val with
  | 0 => .request .r0 1
  | 1 => .call 4 2 .r2
  | 2 => .emit .r0 3
  | 3 => .halt
  | 4 => .make .r1 .nil 5
  | 5 => .make .r2 (.pair .r0 .r1) 6
  | _ => .ret .r2

private def initial (tape : Bits) : BitState 7 :=
  ⟨[],[],⟨[],[],[false,true,false,false],[]⟩,[],0,tape⟩

private def same (a b : FastState 7) : Bool :=
  a.freeze == b.freeze && a.store.cellPrefix == b.store.cellPrefix &&
    a.store.countPrefix == b.store.countPrefix

def main : IO Unit := do
  for tape in [[],[false],[true,false,false]] do
    for cap in [0,1,2,5,6,12] do
      let states := CachedSnapshots.collect code cap (FastState.ofReference (initial tape))
      let suffix := [false,true,false,false]
      let first := CachedStateWire.write states []
      let payload := CachedStateWire.write states (first ++ suffix)
      let some (a,left) := CachedStateWire.read 7 payload | throw (IO.userError "first")
      let some (b,rest) := CachedStateWire.read 7 left | throw (IO.userError "second")
      unless a.length == min (cap+1) 7 && a.length == b.length && a.length == states.length &&
          (a.zip states).all (fun (u,v) => same u v) &&
          (b.zip states).all (fun (u,v) => same u v) && rest == suffix &&
          payload == first ++ first ++ suffix &&
          (CachedStateWire.read 7 first.dropLast).isNone do
        throw (IO.userError "readback")
      unless first.length ≤ StateTraceWire.allowance 7 1 4 cap tape.length do
        throw (IO.userError "space")
      IO.println s!"{tape.length},{cap},{a.length},{first.length}"
  unless (StateFieldWire.getPC 7 (SelfDelimitedWordProgram.encode (7:Nat).bits)).isNone do
    throw (IO.userError "accepted label 7")
  IO.println "PASS invalid PC rejected, concatenated traces, truncated inputs and padded suffixes"
