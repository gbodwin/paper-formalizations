import DirectedFlowCutGap.AddressedShortcutRows

open DirectedFlowCutGap

private def twoPivots : EncodedShortcutReachability.Input 4 :=
  ⟨#v[#v[false,true,false,false],#v[false,false,true,false],
    #v[false,true,false,true],#v[true,false,false,false]],#v[false,true,true,false]⟩

private def chain (n : ℕ) : EncodedShortcutReachability.Input n :=
  ⟨Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1=t.val),
    Vector.ofFn fun v => decide (0<v.val ∧ v.val+1<n)⟩

def main : IO Unit := do
  let closed := AddressedShortcutRows.run twoPivots
  unless closed.1 == twoPivots.materialize.adjacency && closed.2 > 0 do
    throw (IO.userError "the two-pivot row snapshot changed the closed table")
  IO.println "PASS addressed row words preserve every shortcut cell and the cleared diagonal"
  let empty : EncodedShortcutReachability.Input 0 := ⟨#v[],#v[]⟩
  let zero := AddressedShortcutRows.run empty
  unless zero.1.toList.isEmpty && zero.2 > 0 do
    throw (IO.userError "the empty row snapshot changed its setup result")
  IO.println "PASS the empty addressed row snapshot preserves its setup result"
  let n := 12
  let begin ← IO.monoMsNow
  let full := AddressedShortcutRows.run (chain n)
  unless hash (full.1.toList.map Vector.toList) == 2070550336732341013 && full.2 > 0 do
    throw (IO.userError "the twelve-port path changed an output cell")
  let finish ← IO.monoMsNow
  unless full.1 == (chain n).materialize.adjacency do
    throw (IO.userError "the twelve-port snapshot disagrees with the exact reference table")
  IO.println s!"PASS all twelve-port path cells match the earlier run, charge {full.2}, elapsed milliseconds {finish-begin}"
