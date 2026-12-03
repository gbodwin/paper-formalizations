import DirectedFlowCutGap.PhysicalAllowanceFields

open DirectedFlowCutGap
open BinaryRational (Fraction one zero)

private def graph : BinaryFractionalWalkOracle.Adjacency 2 :=
  Vector.ofFn fun i => Vector.ofFn fun j => i != j

private def half : Fraction :=
  ⟨(2^79 : Nat).bits,(2^80 : Nat).bits,by rw [BinaryArithmetic.value_bits]; decide⟩

private def weights : RationalEdgeThresholds.Weights 2 :=
  Vector.ofFn fun i => Vector.ofFn fun j => if i == j then zero else if i == 0 then half else one

def main : IO Unit := do
  let bank := PhysicalAllowanceFields.prepare graph weights
  let edge := PhysicalAllowanceFields.flag bank.1 (1 : Fin (2*2))
  let absent := PhysicalAllowanceFields.flag bank.1 (0 : Fin (2*2))
  unless edge.1 && !absent.1 && bank.2 ≤ PhysicalAllowanceFields.prepareBudget 2 81 &&
      edge.2 ≤ PhysicalAllowanceFields.flagBudget 2 && absent.2 ≤ PhysicalAllowanceFields.flagBudget 2 do
    throw (IO.userError "addressed original adjacency flags or budget disagree")
  IO.println s!"PASS original edge and nonedge flags returned at {edge.2} and {absent.2} work"
  let found := PhysicalAllowanceFields.fraction bank.1 (1 : Fin (2*2))
  match found.1 with
  | some word =>
    unless word.num == half.num && word.den == half.den &&
        found.2 ≤ PhysicalAllowanceFields.fractionBudget 2 81 do
      throw (IO.userError "addressed weight changed the stored unreduced fields")
  | none => throw (IO.userError "addressed weight lookup did not return a fraction")
  IO.println s!"PASS original unreduced rational fields survive addressed lookup at {found.2} work"
