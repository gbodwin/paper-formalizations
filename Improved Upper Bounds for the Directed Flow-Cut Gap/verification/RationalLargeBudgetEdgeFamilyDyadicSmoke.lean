import DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyDyadic

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic

def main : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let weights : RationalEdgeThresholds.Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let cuts := (RationalLargeBudgetEdgeFamily.family graph weights).cuts
  let target : Finset (Fin 2 × Fin 2) := {(0,1)}
  unless cuts.length == 17 && cuts.all (fun cut => decide (cut = target)) do
    throw (IO.userError "the rational family failed on the one-edge stable band")
  let width := FairBitWords.width cuts.length
  let suffix : Bits := [true,false,true,false]
  let some ((some picked,_),(rest,used)) := RationalLargeBudgetEdgeFamilyTape.draw graph weights 1
      (List.replicate width false ++ suffix) |
    throw (IO.userError "the rational sampler did not return a cut")
  unless decide (picked = target) && rest == suffix && used == width do
    throw (IO.userError "the rational sampler changed the cut or unread tape")
  IO.println s!"PASS stable-band rational family with {cuts.length} cuts, selected the sole arc and retained four unread bits"
