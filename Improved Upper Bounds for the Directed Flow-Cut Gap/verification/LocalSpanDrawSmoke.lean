import DirectedFlowCutGap.LocalSpanDraw

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let label : Fin 22 → Fin 2 := fun i => if i.val < 5 then 0 else 1
  let A : Adjacency 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide ((j.val = i.val+1 ∧ j.val < 5) ∨ (i.val = 3 ∧ j.val = 2) ∨ (i.val = 4 ∧ j.val = 3))
  let first : Fraction := ⟨(9 : Nat).bits, (20 : Nat).bits, by decide⟩
  let second : Fraction := ⟨(7 : Nat).bits, (20 : Nat).bits, by decide⟩
  let backward : Fraction := ⟨(3 : Nat).bits, (20 : Nat).bits, by decide⟩
  let tenth : Fraction := ⟨(1 : Nat).bits, (10 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    if i.val = 0 then first else if i.val = 1 then second else if j < i then backward else tenth
  unless RationalEdgeDecomposition.originalTotal A w == 13/10 &&
      (LabelledLocalSpan.members label 0).card == 5 && RationalEdgeThresholds.far A w (0,4) &&
      !LabelledSurplusDraw.check A w label && LocalSpanDraw.check A w label do
    throw (IO.userError "fixture did not separate the ambient and local guard")
  let suffix := [true,false,true,false]
  match LocalSpanDraw.draw A w label 1 (List.replicate 6 false ++ suffix) with
  | some (some ((some cut,_),(rest,used))) =>
    unless cut.card == 1 && (decide ((0,1) ∈ cut) || decide ((1,2) ∈ cut)) &&
        used == 6 && rest == suffix do
      throw (IO.userError "local guard returned the wrong cut or tape")
  | _ => throw (IO.userError "the local guard did not reach its indexed cut")
  IO.println "PASS the five-vertex label guard accepts weight 13/10 at ambient n=22 where the earlier guard refuses, cut and suffix 1010 preserved"
