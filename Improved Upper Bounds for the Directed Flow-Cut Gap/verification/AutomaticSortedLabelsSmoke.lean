import DirectedFlowCutGap.AutomaticSortedLabels

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let first : Fraction := ⟨(1 : Nat).bits ++ [false,false], (2 : Nat).bits, by decide⟩
  let second : Fraction := ⟨(1 : Nat).bits, (5 : Nat).bits ++ [false,false], by decide⟩
  let low : Fraction := ⟨(3 : Nat).bits, (20 : Nat).bits ++ [false], by decide⟩
  let A : Adjacency 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide ((j.val = i.val+1 ∧ j.val < 5) ∨ (i.val = 3 ∧ j.val = 2) ∨ (i.val = 4 ∧ j.val = 3))
  let w : RationalEdgeThresholds.Weights 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    if i.val = 0 then first else if i.val = 1 || j < i then second else low
  let original := MeasuredRescaleWire.encode A w
  let suffix := [true,false,true,false]
  let tape := List.replicate 6 false ++ suffix
  unless RationalEdgeDecomposition.originalTotal A w == 7/5 &&
      RationalEdgeThresholds.far A w (0,4) &&
      (AutomaticMeteredLabels.draw original 1 tape).1.isNone do
    throw (IO.userError "the original frame does not isolate the sorted fallback")
  let result := AutomaticSortedLabels.draw original 1 tape
  match result.1 with
  | some ⟨22,some ((some cut,_),(rest,used))⟩ =>
    unless cut.card == 1 && decide ((0,1) ∈ cut) && rest == suffix && used == 6 do
      throw (IO.userError "the sorted automatic draw changed the cut or tape")
  | _ => throw (IO.userError "the sorted automatic route did not accept its original frame")
  match (AutomaticSortedLabels.draw original 1 []).1 with
  | some ⟨22,none⟩ => pure ()
  | _ => throw (IO.userError "exhausted tape was not distinguished from graph refusal")
  unless (AutomaticSortedLabels.draw [] 1 tape).1.isNone do
    throw (IO.userError "the sorted automatic route accepted malformed graph bits")
  IO.println s!"PASS sorted automatic original graph accepts via fallback, demanded cut and suffix 1010, charge {result.2}"
  IO.println "PASS sorted automatic original graph distinguishes exhausted tape from malformed graph bits"
