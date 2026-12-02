import DirectedFlowCutGap.LabelledHeavyResidual

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let label : Fin 22 → Fin 2 := fun i => if i.val < 11 then 0 else 1
  let localIndex : Fin 22 → Nat := fun i => i.val % 11
  let bridge : RationalExactEdgeOracle.Edge 22 := (10,11)
  let A : Adjacency 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide ((i,j) = bridge ∨ (label i = label j ∧ (localIndex j = localIndex i + 1 ∨ localIndex j ≤ localIndex i)))
  let eighth : Fraction := ⟨(1 : Nat).bits, (8 : Nat).bits, by decide⟩
  let tenth : Fraction := ⟨(1 : Nat).bits, (10 : Nat).bits, by decide⟩
  let quarter : Fraction := ⟨(1 : Nat).bits, (4 : Nat).bits, by decide⟩
  let loops : Fraction := ⟨(1 : Nat).bits, (176 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    if (i,j) = bridge then eighth else if i = j then loops else if i < j then tenth else quarter
  let H := HeavyResidualSurplusQuota.heavy A w
  let R := HeavyResidualSurplusQuota.remove A H
  unless decide (bridge ∈ H) && H.card == 111 && !LabelledSurplusDraw.check A w label &&
      LabelledSurplusDraw.check R w label && RationalEdgeDecomposition.originalTotal R w == 17/8 &&
      RationalEdgeThresholds.far A w (0,10) && RationalEdgeThresholds.far A w (11,21) &&
      RationalEdgeThresholds.far A w (0,21) do
    throw (IO.userError "heavy bridge fixture lost its original demands or labeled residual")
  let unread := [true,false,true,false]
  let complete := List.replicate 6 false ++ unread
  let actual := EncodedSolverBits.run (BinaryFamilySampler.chooseAt (LabelledHeavyResidual.build A w label) 1) complete
  match actual with
  | some ((some cut,_),(rest,used)) =>
    unless cut.card == 113 && decide (H ⊆ cut) && rest == unread && used == 6 &&
        (List.range 10).any (fun i => decide ((Fin.ofNat 22 i, Fin.ofNat 22 (i+1)) ∈ cut)) &&
        (List.range' 11 10).any (fun i => decide ((Fin.ofNat 22 i, Fin.ofNat 22 (i+1)) ∈ cut)) do
      throw (IO.userError "selected lift lost a local chain, paid arc or suffix")
  | _ => throw (IO.userError "indexed heavy lift did not return a cut")
  IO.println "PASS paid a connecting heavy bridge and 110 other arcs, selected both residual chain cuts, preserved suffix 1010"
