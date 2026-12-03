import DirectedFlowCutGap.BinaryLargestQuota
import DirectedFlowCutGap.LocalSpanDraw

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def entry (num den : Bits) (positive : 0 < BinaryArithmetic.value den)
    (numFit : num.length ≤ 7) (denFit : den.length ≤ 7) : BinaryLargestQuota.Entry 7 :=
  ⟨⟨num,den,positive⟩,numFit,denFit⟩

def main : IO Unit := do
  let low := entry ((3 : Nat).bits ++ [false,false]) ((20 : Nat).bits ++ [false]) (by decide) (by decide) (by decide)
  let mid := entry (1 : Nat).bits ((5 : Nat).bits ++ [false,false]) (by decide) (by decide) (by decide)
  let entries := [low,mid,mid,low,mid]
  let short := BinaryLargestQuota.run 4 entries
  let ambient := BinaryLargestQuota.run 20 entries
  let empty := BinaryLargestQuota.run 0 entries
  unless (decode short.1).value == 3/4 && (decode ambient.1).value == 9/10 &&
      (decode empty.1).value == 0 && 0 < short.2 && 0 < empty.2 && short.2 < ambient.2 do
    throw (IO.userError "the measured top-quota sum changed")
  IO.println s!"PASS binary top quota 3/4, ambient 9/10 and empty 0, charges {short.2}, {ambient.2}, {empty.2}"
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
      !LabelledSurplusDraw.check A w label && LocalSpanDraw.check A w label &&
        LocalSpanDraw.checkSorted A w label do
    throw (IO.userError "fixture did not separate the ambient and local guard")
  let suffix := [true,false,true,false]
  match LocalSpanDraw.drawSorted A w label 1 (List.replicate 6 false ++ suffix) with
  | some (some ((some cut,_),(rest,used))) =>
    unless cut.card == 1 && decide ((0,1) ∈ cut) &&
        used == 6 && rest == suffix do
      throw (IO.userError "local guard returned the wrong cut or tape")
  | _ => throw (IO.userError "the local guard did not reach its indexed cut")
  IO.println "PASS sorted local guard at weight 7/5 reaches the demanded cut and preserves suffix 1010"
