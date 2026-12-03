import DirectedFlowCutGap.AddressedVectorSetup

open DirectedFlowCutGap
open BinaryArithmetic

private def orderedWords : Vector Bits 10 :=
  #v[[],[true],[false],[false,true],[],[true,true],[true,false,true],[],[false,false,true],List.replicate 81 true]

private def orderedIndices : List (Fin 10) := [0,1,2,3,4,7,8,9,0,9]

private def check (base source : Bits) : Option (List Bits × Nat) :=
  AddressedVectorSetup.readMany base orderedWords orderedIndices source

private def checkRead (label : String) (base tape : Bits) (expectedCharge : Nat) : IO Unit := do
  let some (words, charge) := check base tape | throw (IO.userError s!"{label}: missing readback")
  unless words == orderedIndices.map (fun i => orderedWords[i.val]) && charge == expectedCharge do
    throw (IO.userError s!"{label}: wrong word or recorded charge {charge}")
  IO.println s!"PASS {label}, ordered words and recorded charge {charge}"

def main : IO Unit := do
  checkRead "zero base through binary carry boundaries" [] [true,false] 18779017
  checkRead "padded base with stored empty and wide words" [true,true,true,false,false] [] 22294227
  let (initial, charge) := AddressedVectorSetup.pack (0 : Fin 1) [] (#v[] : Vector Bits 0) [true]
  unless initial.source == [true] && charge == 74 do
    throw (IO.userError s!"empty bank: wrong tape or recorded charge {charge}")
  IO.println "PASS empty bank preserves the tape and recorded charge 74"
