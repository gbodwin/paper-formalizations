import DirectedFlowCutGap.AddressedShortcutMatrix

open DirectedFlowCutGap

private def input : EncodedShortcutReachability.Input 4 :=
  ⟨#v[#v[false,true,false,false],#v[false,false,true,false],
    #v[false,true,false,true],#v[true,false,false,false]],#v[false,true,true,false]⟩

def main : IO Unit := do
  let result := AddressedShortcutMatrix.runWithAddressedFlags input
  unless result.1 == input.materialize.adjacency && result.2>0 do
    throw (IO.userError "the addressed all-pairs closure changed a shortcut")
  unless result.1[0][3] && !result.1[3][1] && !result.1[1][1] do
    throw (IO.userError "the closure lost a removed-pivot path, crossed a survivor, or kept a self shortcut")
  IO.println "PASS the closure with addressed pivot flags matches all sixteen cells, including a two-pivot path and loop exclusion"
  let direct := { input with removed := #v[false,false,false,false] }
  let result := AddressedShortcutMatrix.runWithAddressedFlags direct
  unless result.1 == input.adjacency && result.2>0 do
    throw (IO.userError "the closure used an unremoved pivot")
  IO.println "PASS physical flag checks skip unremoved pivots and preserve exactly the direct loop-free adjacency"
  let empty : EncodedShortcutReachability.Input 0 := ⟨#v[],#v[]⟩
  let result := AddressedShortcutMatrix.runWithAddressedFlags empty
  unless result.1.toList.isEmpty && result.2>0 do
    throw (IO.userError "the empty shortcut matrix lost its setup charge")
  IO.println "PASS the empty addressed shortcut phase retains its setup charge"
