import DirectedFlowCutGap.SurplusExcessWire

open DirectedFlowCutGap BinaryArithmetic BinaryRational BinaryFractionalWalkOracle
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide (j.val = i.val + 1 ∨ j.val ≤ i.val)
  let large : Fraction := ⟨(9 : Nat).bits, (20 : Nat).bits, by decide⟩
  let short : Fraction := ⟨[true], (80 : Nat).bits, by decide⟩
  let other : Fraction := ⟨[true], (330 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => if i < j then if i.val < 2 then large else short else other
  let total := RationalEdgeDecomposition.originalTotal A w
  let forced := RationalNearUnitEdgeFamily.mandatory A w
  let ceiling := SurplusExcessWire.ceiling 11
  unless total == 6/5 && forced.card == 2 &&
      RationalPositiveArcEdgeFamily.count A w == 76 &&
      SurplusExcess.excess A w ceiling == 0 &&
      !decide (NormalizedSurplusQuota.Band 11 total forced.card) &&
      decide (SurplusExcess.admitted A w ceiling) &&
      decide ((0,10) ∈ RationalEdgeThresholds.demands A w) do
    throw (IO.userError "fixture did not distinguish old and refined surplus guards on the original demand")
  let L := NormalizedSurplusQuota.cuts A w
  unless L.length == 22 && L.all (fun cut => cut.card == 1 && decide (cut ⊆ forced)) do
    throw (IO.userError "refined surplus guard lost the mandatory quota family")
  let source := MeasuredRescaleWire.encode A w
  let suffix : Bits := [true,false,true,false]
  let tape := List.replicate 5 false ++ suffix
  unless (NormalizedSurplusQuotaWire.draw source 1 tape).isNone do
    throw (IO.userError "old original-frame guard accepted the witness")
  match SurplusExcessWire.draw source 1 tape with
  | some ⟨11,some ((some cut,_),(rest,used))⟩ =>
    unless L.head? == some cut && rest == suffix && used == 5 do
      throw (IO.userError "new original-frame guard changed the demanded cut or suffix")
  | _ => throw (IO.userError "refined surplus draw rejected the witness")
  unless (SurplusExcessWire.draw [true] 1 tape).isNone do
    throw (IO.userError "malformed source refused by neither parser nor guard")
  IO.println "PASS refined surplus accepted 76 arcs at original weight 6/5, 22 demanded quotas and exact unread tape"
