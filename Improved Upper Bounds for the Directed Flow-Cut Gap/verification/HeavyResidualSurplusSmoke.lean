import DirectedFlowCutGap.HeavyResidualSurplusQuotaWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide (j.val = i.val + 1 ∨ j.val ≤ i.val)
  let tenth : Fraction := ⟨(1 : Nat).bits, (10 : Nat).bits, by decide⟩
  let quarter : Fraction := ⟨(1 : Nat).bits, (4 : Nat).bits, by decide⟩
  let loops : Fraction := ⟨(1 : Nat).bits, (176 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 11 := Vector.ofFn fun i =>
    Vector.ofFn fun j => if i = j then loops else if i < j then tenth else quarter
  let H := HeavyResidualSurplusQuota.heavy A w
  let rest := HeavyResidualSurplusQuota.remove A H
  let total := RationalEdgeDecomposition.originalTotal A w
  let reduced := RationalEdgeDecomposition.originalTotal rest w
  let common := RationalNearUnitEdgeFamily.mandatory rest w
  unless total == 237/16 && reduced == 17/16 && H.card == 55 && common.card == 10 &&
      RationalPositiveArcEdgeFamily.count A w == 76 &&
      decide (NormalizedSurplusQuota.Band 11 reduced common.card) do
    throw (IO.userError "fixture missed the heavy residual quota family")
  unless decide ((0,10) ∈ RationalEdgeThresholds.demands A w) do
    throw (IO.userError "fixture did not carry the original threshold demand")
  let L := HeavyResidualSurplusQuota.cuts A w
  unless L.length == 20 && L.all (fun cut => decide (H ⊆ cut) && cut.card == 56) do
    throw (IO.userError "heavy arcs or normalized chain quotas were lost")
  let source := MeasuredRescaleWire.encode A w
  let suffix : Bits := [true,false,true,false]
  let tape := List.replicate 5 false ++ suffix
  match HeavyResidualSurplusQuotaWire.draw source 1 tape with
  | some ⟨11, some ((some cut, _), (rest, used))⟩ =>
    unless L.head? == some cut && rest == suffix && used == 5 do
      throw (IO.userError "the literal draw changed the expected cut or tape")
  | _ => throw (IO.userError "original dense residual frame refused")
  IO.println "PASS 76 positive original arcs at total 237/16, 55 paid arcs, residual total 17/16, 20 cuts and exact unread tape"
