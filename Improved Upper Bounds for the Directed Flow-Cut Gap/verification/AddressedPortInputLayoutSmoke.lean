import DirectedFlowCutGap.AddressedPortInputLayout

open DirectedFlowCutGap EncodedUnitCostReplication EncodedPortPreparation RawNonnegativeRational

def main : IO Unit := do
  let D : Input 2 := ⟨#v[#v[false,true],#v[false,false]],#v[Code.zero,Code.one],#v[Code.one,Code.one]⟩
  let layout := AddressedPortInputLayout.run D (lowMask D)
  let expected := portData D
  unless layout.1.adjacency == expected.adjacency && layout.1.removed == expected.removed && layout.2>0 do
    throw (IO.userError "closed port layout changed an old adjacency or removal flag")
  unless layout.1.adjacency[2][4] && layout.1.removed.toList==[true,false,false,false,false,false] do
    throw (IO.userError "the layout lost the permanent same-vertex source-to-sink arc or removed a permanent port")
  IO.println "PASS the addressed port layout matches all 36 adjacency cells and keeps permanent ports and their zero-length arc"
  let empty : Input 0 := ⟨#v[],#v[],#v[]⟩
  let layout := AddressedPortInputLayout.run empty #v[]
  unless layout.1.adjacency.toList.isEmpty && layout.1.removed.toList.isEmpty && layout.2>0 do
    throw (IO.userError "the empty layout lost its measured initialization")
  IO.println "PASS the empty port input preserves its dimensions and measured initialization"
