import DirectedFlowCutGap.MeasuredUnitBudgetTotalWire

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def lengths (last : ℚ≥0) : RationalEdgeThresholds.Weights 3 :=
  #v[#v[zero,word (1/5),zero],#v[zero,zero,word last],#v[zero,zero,zero]]

def main : IO Unit := do
  let rest : Bits := [true,false,true,false]
  let source := MeasuredRescaleWire.encode chain (lengths (4/5))
  let shortTape : Bits := [true,true,true,false]
  let short := MeasuredUnitBudgetTotalWire.draw source 2 shortTape
  let previous := MeasuredUnitBudgetWire.draw source 2 shortTape
  let some ⟨3,none⟩ := short.1 | throw (IO.userError "the short frame changed its optional result")
  let some ⟨3,none⟩ := previous.1 | throw (IO.userError "the earlier wire did not reject the short tape")
  let family : List (Finset (Fin 3 × Fin 3)) := {(0,1)} :: List.replicate 4 {(1,2)}
  let drawFee := (MeasuredFamilySampler.draw family 2 shortTape).2
  unless previous.2 == 14663 && drawFee > 0 && short.2 == previous.2 + drawFee &&
      short.2 ≤ MeasuredUnitBudgetTotalWire.budget 3 source.length 2 do
    throw (IO.userError "the short frame lost reached work or changed the deterministic preparation fee")
  IO.println s!"PASS truncated second trial retains the original preparation and reached sampling fees, total {short.2}"
  let tape := [true,true,true,false,false,false] ++ rest
  let complete := MeasuredUnitBudgetTotalWire.draw source 2 tape
  let some ⟨3,some ((some first,paid),(suffix,used))⟩ := complete.1 |
    throw (IO.userError "the complete two-trial frame did not select a cut")
  unless decide (first = {(0,1)}) && used == 6 && suffix == rest && complete.2 == previous.2 + paid do
    throw (IO.userError "the complete frame changed its cut, unread tape or combined fee")
  IO.println s!"PASS complete second trial returns the original arc and exact unread suffix, total {complete.2}"
  for bad in [[],MeasuredRescaleWire.encode chain (lengths 1)] do
    let current := MeasuredUnitBudgetTotalWire.draw bad 2 tape
    let before := MeasuredUnitBudgetWire.draw bad 2 tape
    unless current.1.isNone && current.2 == before.2 do
      throw (IO.userError "an invalid or off-budget frame incurred a draw fee")
  IO.println "PASS malformed and off-budget frames keep their earlier fee"
