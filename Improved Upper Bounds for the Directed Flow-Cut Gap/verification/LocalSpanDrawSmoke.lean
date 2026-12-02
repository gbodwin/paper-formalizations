import DirectedFlowCutGap.LocalSpanDraw

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let label : Fin 22 → Fin 2 := fun i => if i.val < 5 then 0 else 1
  let A : Adjacency 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide ((j.val = i.val+1 ∧ j.val < 5) ∨ (i.val = 3 ∧ j.val = 2) ∨ (i.val = 4 ∧ j.val = 3))
  let first : Fraction := ⟨(1 : Nat).bits, (2 : Nat).bits, by decide⟩
  let second : Fraction := ⟨(1 : Nat).bits, (5 : Nat).bits, by decide⟩
  let low : Fraction := ⟨(3 : Nat).bits, (20 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    if i.val = 0 then first else if i.val = 1 || j < i then second else low
  let localGraph := RefinedSurplusBlocks.restrict A (LabelledSurplusDraw.block A label 0)
  let ambientCeilingTest := (RetainedTapeInput.allPairs 22).any fun e =>
    decide (SurplusExcess.admittedWithin localGraph w 21 (RationalEdgeDecomposition.originalWeight localGraph w e))
  unless RationalEdgeDecomposition.originalTotal A w == 7/5 && !ambientCeilingTest &&
      decide (SurplusExcess.admittedWithin localGraph w 5 (3/20)) &&
      (LabelledLocalSpan.members label 0).card == 5 && RationalEdgeThresholds.far A w (0,4) &&
      !LabelledSurplusDraw.check A w label && LocalSpanDraw.check A w label do
    throw (IO.userError "fixture did not separate the ambient and local guard")
  let suffix := [true,false,true,false]
  match LocalSpanDraw.draw A w label 1 (List.replicate 6 false ++ suffix) with
  | some (some ((some cut,_),(rest,used))) =>
    unless cut.card == 1 && decide ((0,1) ∈ cut) &&
        used == 6 && rest == suffix do
      throw (IO.userError "local guard returned the wrong cut or tape")
  | _ => throw (IO.userError "the local guard did not reach its indexed cut")
  IO.println "PASS every ambient ceiling fails at weight 7/5, the five-vertex span accepts, and the cut preserves suffix 1010"
