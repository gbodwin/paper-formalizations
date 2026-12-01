import DirectedFlowCutGap.MeasuredUnitBudgetFamily

open DirectedFlowCutGap BinaryArithmetic BinaryRational
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def oneFifth : Fraction := ⟨[true,false,false],[true,false,true,false],by decide⟩
private def fourFifths : Fraction := ⟨[false,false,true,false],[true,false,true,false],by decide⟩
private def twoThirds : Fraction := ⟨[false,true,false],[true,true,false],by decide⟩

def main : IO Unit := do
  let dimension : ℕ := 2^90
  let vertices := dimension.bits++[false,false]
  let quotient := BinaryUnitBudgetQuota.count vertices twoThirds
  unless quotient.1 == 4*dimension/3 && quotient.2 ≤ BinaryUnitBudgetQuota.budget vertices.length do
    throw (IO.userError "the binary quota failed on a padded 93-bit dimension")
  IO.println s!"PASS padded 93-bit dimension and fraction return the exact quota, with {quotient.2} recorded work"
  let chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let weights : Weights 3 := #v[#v[zero,oneFifth,zero],#v[zero,zero,fourFifths],#v[zero,zero,zero]]
  let output := MeasuredUnitBudgetFamily.build [true,true,false] chain weights
  let expected : List (Finset (Fin 3 × Fin 3)) := {(0,1)}::List.replicate 4 {(1,2)}
  unless decide (output.1 = expected) &&
      decide (output.1 = RationalUnitBudgetEdgeFamily.cuts chain weights) &&
      output.2 ≤ MeasuredUnitBudgetFamily.scanBudget 4 9 6 do
    throw (IO.userError "the measured quota list changed the original cut order or fee bound")
  IO.println s!"PASS ordered quota scan agrees with the original five-cut family, with {output.2} recorded work"
