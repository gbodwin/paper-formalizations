import DirectedFlowCutGap.BudgetProfileShortcuts

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let two := BudgetProfileShortcuts.build 2
  let three := BudgetProfileShortcuts.build 3
  let four := BudgetProfileShortcuts.build 4
  unless UniversalEdgeBudgetProfile.lookup (n := 2) two 1 == 1 &&
      UniversalEdgeBudgetProfile.lookup (n := 3) three (5/4) == 1 &&
      UniversalEdgeBudgetProfile.lookup (n := 3) three (3/2) == 2 &&
      UniversalEdgeBudgetProfile.lookup (n := 4) four 1 == 1 &&
      UniversalEdgeBudgetProfile.lookup (n := 4) four (5/4) == 2 do
    throw (IO.userError "a shortcut changed an exact open or closed cutoff")
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : RationalEdgeThresholds.Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let suffix : Bits := [true,false,true,false]
  let width := FairBitWords.width (RationalWeakFamily.edgeRounds 2 1)
  let tape := List.replicate width false ++ suffix
  let observed := BudgetProfileShortcuts.draw (MeasuredRescaleWire.encode A w) 1 tape
  match observed.1 with
  | some ⟨2,some ((some cut,_),(rest,used))⟩ =>
    let expected : Finset (Fin 2 × Fin 2) := {(0,1)}
    unless decide (cut = expected) && rest == suffix && used == width && 0 < observed.2 do
      throw (IO.userError "the exact small profile changed the cut or unread tape")
  | _ => throw (IO.userError "the exact generated small profile failed the original edge draw")
  IO.println s!"PASS exact generated profiles for two through four vertices and measured original one-arc draw, charge {observed.2}"
