import DirectedFlowCutGap.AddressedSampleFrameCodec

open DirectedFlowCutGap AddressedSampleFrameCodec

def main : IO Unit := do
  let large := 2^67+9
  let frames : List (Frame 3) :=
    [⟨.cut #v[true,false,true],large,19,large+1⟩,
     ⟨.infeasible (2,1),5,large+2,1⟩,
     ⟨.invalid,2,0,large+3⟩]
  match run frames with
  | some ([first,second,third],fee) =>
    match first.output, second.output, third.output with
    | .cut mask, .infeasible (s,t), .invalid =>
      unless mask.toList == [true,false,true] && s.val == 2 && t.val == 1 &&
          first.selectedFee == large && first.sampleFee == 19 && first.measuredWork == large+1 &&
          second.selectedFee == 5 && second.sampleFee == large+2 && second.measuredWork == 1 &&
          third.selectedFee == 2 && third.sampleFee == 0 && third.measuredWork == large+3 && fee > 0 do
        throw (IO.userError "the addressed sample frames changed a mask, demand or fee")
      IO.eprintln "PASS addressed sample words preserve three output variants, their order and all fee fields"
    | _,_,_ => throw (IO.userError "the addressed sample frames changed an output tag")
  | _ => throw (IO.userError "the addressed sample frame codec changed the list shape")
