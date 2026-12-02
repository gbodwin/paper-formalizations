import DirectedFlowCutGap.MeteredLabelledDraw

open DirectedFlowCutGap BinaryArithmetic BinaryRational BinaryFractionalWalkOracle
open scoped NNRat

def main : IO Unit := do
  let label := fun i : Fin 22 => i.val / 11
  let index := fun i : Fin 22 => i.val % 11
  let A : Adjacency 22 := Vector.ofFn fun i =>
    Vector.ofFn fun j =>
      decide (label i = label j ∧ (index j = index i + 1 ∨ index j ≤ index i))
  let equal : Fraction := ⟨(9 : Nat).bits, (20 : Nat).bits, by decide⟩
  let unequal₀ : Fraction := ⟨(12 : Nat).bits, (25 : Nat).bits, by decide⟩
  let unequal₁ : Fraction := ⟨(21 : Nat).bits, (50 : Nat).bits, by decide⟩
  let light : Fraction := ⟨[true], (80 : Nat).bits, by decide⟩
  let other : Fraction := ⟨[true], (330 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 22 := Vector.ofFn fun i =>
    Vector.ofFn fun j =>
      if index i < index j then
        if index i < 2 then
          if label i = 0 then equal else if index i = 0 then unequal₀ else unequal₁
        else light
      else other
  let owners : Fin 22 → Fin 2 := fun i => if label i = 0 then 0 else 1
  let sparseNames : Fin 22 → Fin 1000000 := fun i => if label i = 0 then 123 else 999987
  let inconsistent : Fin 22 → Fin 1000000 := fun i => if i.val % 2 = 0 then 123 else 999987
  let unread := [true,false,true,false]
  let accepted := List.replicate 6 false ++ unread
  let baseline := LabelledSurplusDraw.draw A w owners 1 accepted
  let measured := MeteredLabelledDraw.draw A w sparseNames 1 accepted
  match measured.1, baseline with
  | some (some ((some cut,fee),(rest,used))), some (some ((some exact,expectedFee),(expectedRest,expectedUsed))) =>
    unless (UsedSurplusLabels.ordered sparseNames).length == 2 && cut.card == 2 &&
        (RetainedTapeInput.allPairs 22).all (fun e => decide (e ∈ cut) == decide (e ∈ exact)) &&
        rest == unread && used == 6 && fee == expectedFee && rest == expectedRest && used == expectedUsed do
      throw (IO.userError "metered slot changed the selected cut or literal tape")
  | _, _ => throw (IO.userError "metered labels failed to produce a cut")
  IO.println s!"PASS two reached labels in a million-value alphabet, six bits and exact suffix, charge {measured.2}"
  let exhausted := MeteredLabelledDraw.draw A w sparseNames 1 (List.replicate 5 false)
  let bounded := MeteredLabelledDraw.draw A w sparseNames 1 (List.replicate 6 true ++ unread)
  let refused := MeteredLabelledDraw.draw A w inconsistent 1 accepted
  match exhausted.1, bounded.1, refused.1 with
  | some none, some (some ((none,_),(rest,used))), none =>
    unless used == 6 && rest == unread && refused.2 < measured.2 do
      throw (IO.userError "the metered refusal or bounded tape accounting changed")
  | _, _, _ => throw (IO.userError "the metered entry conflated refusal or exhaustion")
  IO.println s!"PASS distinct metered exhaustion, rejection and invalid labels, charges {exhausted.2}, {bounded.2}, {refused.2}"
  let vacant : Adjacency 22 := Vector.ofFn fun _ => Vector.ofFn fun _ => false
  match (MeteredLabelledDraw.draw vacant w sparseNames 1 accepted).1 with
  | some (some ((some cut,_),(rest,used))) =>
    unless cut.card == 0 && used == 6 && rest == unread do
      throw (IO.userError "below-unit blocks did not emit the empty cut with literal suffix")
  | _ => throw (IO.userError "below-unit metered family refused")
  IO.println "PASS below-unit label blocks use their singleton empty family"
