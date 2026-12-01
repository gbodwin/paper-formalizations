import DirectedFlowCutGap.PaidVertexAmplification

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalRows BinaryRational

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
  have fields (i : Fin 2) : StoredBounded (get input.costs i) 3 := by
    fin_cases i <;> exact ⟨by decide,by decide⟩
  let reference := PaidVertexAmplification.runWithMachinePricesAndComparisons input 3 round 0 1 3 plan 7 11
  let actual := fun bits => PaidVertexAmplification.runWithMachineCoverRowsAndComparisons
    input round 0 1 3 plan 7 11 bits (by decide : 1 ≤ 3) fields
  let tape : Bits := [false,false,true,false,false,true]
  let old := reference tape
  let new := actual tape
  let some previous := old.1.1 | throw (IO.userError "reference returned no cut for the two samples")
  let some reached := new.1.1 | throw (IO.userError "machine row selection returned no cut for the two samples")
  let .cut oldMask := previous.output | throw (IO.userError "reference returned a witness for the two samples")
  let .cut newMask := reached.output | throw (IO.userError "machine row selection returned a witness for the two samples")
  unless oldMask.toList == [true,false] && newMask.toList == oldMask.toList &&
      previous.suffix == [false,true] && reached.suffix == previous.suffix && new.2 > 0 do
    throw (IO.userError "the combined machine row and sample choices changed the cut or unread tape")
  IO.println "PASS actual framed rows and restored samples choose the cheaper cut and preserve the suffix"
  let firstOld := reference [true]
  let firstNew := actual [true]
  let laterOld := reference [false,false,true]
  let laterNew := actual [false,false,true]
  unless firstOld.1.1.isNone && firstNew.1.1.isNone && firstOld.1.2 == firstNew.1.2 && firstOld.2 == firstNew.2 &&
      laterOld.1.1.isNone && laterNew.1.1.isNone && laterNew.1.2 > 0 && laterNew.2 > 0 do
    throw (IO.userError "the combined machine choices changed a tape failure or discarded its charge")
  IO.println "PASS actual row and sample tape exhaustion returns the same failure and retains reached work"
