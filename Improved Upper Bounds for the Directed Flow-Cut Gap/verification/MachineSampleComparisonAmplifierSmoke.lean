import DirectedFlowCutGap.PaidVertexAmplification

open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main : IO Unit := do
  let two : Fraction := ⟨[false,true],[true],by decide⟩
  let input : BinaryFractionalGuesses.Input 2 :=
    ⟨#v[#v[false,false],#v[false,false]],[],#v[one,two]⟩
  let row : FractionalCoverRawCore.RawRow 2 :=
    #v[RawNonnegativeRational.Code.one,RawNonnegativeRational.Code.one]
  let plan : PhysicalCoverReader.Plan 2 := .covers [row,row]
  let round : PaidVertexSampling.Runner 2 := fun _ _ tape =>
    match tape with
    | [] => (none,17)
    | bit::rest => (some ⟨#v[bit,!bit],rest,7⟩,11)
  let reference := PaidVertexAmplification.runWithStreamedSampleRestoration input round 0 1 3 plan 7 11
  let actual := PaidVertexAmplification.runWithMachinePricesAndComparisons input 3 round 0 1 3 plan 7 11
  let tape : Bits := [false,false,true,true,false,true]
  let old := reference tape
  let new := actual tape
  let some previous := old.1.1 | throw (IO.userError "the reference returned no cut")
  let some reached := new.1.1 | throw (IO.userError "the machine-price comparison amplifier returned no cut")
  let .cut first := previous.output | throw (IO.userError "the reference result was not a cut")
  let .cut selected := reached.output | throw (IO.userError "the machine-scored result was not a cut")
  unless first.toList == [true,false] && selected.toList == first.toList &&
      previous.suffix == [false,true] && reached.suffix == previous.suffix && new.2 > 0 do
    throw (IO.userError "machine pricing changed the restored sample choice or unread bits")
  IO.println "PASS the streamed amplifier prices and compares both reached samples and preserves the cheaper mask and suffix"
  let tiedInput := { input with costs := #v[one,one] }
  let tied := PaidVertexAmplification.runWithMachinePricesAndComparisons tiedInput 3 round 0 1 3 plan 7 11 tape
  let some winning := tied.1.1 | throw (IO.userError "the tied samples returned no cut")
  let .cut earlier := winning.output | throw (IO.userError "the tied samples returned a witness")
  unless earlier.toList == [false,true] && winning.suffix == [false,true] do
    throw (IO.userError "the machine comparison changed which sample wins a tie or consumed extra tape")
  IO.println "PASS the streamed amplifier retains the earlier sample on equal exact prices"
  let oldFirst := reference []
  let newFirst := actual []
  let oldSecond := reference [false,false,true]
  let newSecond := actual [false,false,true]
  unless oldFirst.1.1.isNone && newFirst.1.1.isNone &&
      oldSecond.1.1.isNone && newSecond.1.1.isNone &&
      newFirst.1.2 == oldFirst.1.2 && newSecond.1.2 == oldSecond.1.2 &&
      newFirst.2 == oldFirst.2 && newSecond.2 == oldSecond.2 do
    throw (IO.userError "the machine-price comparison amplifier changed an incomplete tape result or its work")
  IO.println "PASS first and later tape exhaustion retain the previous result and exact measured work"
