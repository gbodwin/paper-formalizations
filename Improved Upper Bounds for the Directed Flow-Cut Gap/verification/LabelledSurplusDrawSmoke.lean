import DirectedFlowCutGap.LabelledSurplusDraw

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
  let inconsistent : Fin 22 → Fin 2 := fun i => if i.val % 2 = 0 then 0 else 1
  unless LabelledSurplusDraw.check A w owners && !LabelledSurplusDraw.check A w inconsistent &&
      RationalEdgeThresholds.far A w (0,10) && RationalEdgeThresholds.far A w (11,21) do
    throw (IO.userError "label checker or original demanded pairs changed")
  let unread := [true,false,true,false]
  let accepted := List.replicate 6 false ++ unread
  match LabelledSurplusDraw.draw A w owners 1 accepted with
  | some (some ((some cut,_),(rest,used))) =>
    unless cut.card == 2 && (decide ((0,1) ∈ cut) || decide ((1,2) ∈ cut)) &&
        (decide ((11,12) ∈ cut) || decide ((12,13) ∈ cut)) &&
        rest == unread && used == 6 do
      throw (IO.userError "selected slot lost a demand or changed the unused tape")
  | _ => throw (IO.userError "verified labeling failed to return a selected cut")
  IO.println "PASS checked labels on 22 vertices returned a two-arc cut after six bits with suffix 1010"
  match LabelledSurplusDraw.draw A w owners 1 (List.replicate 6 true ++ unread) with
  | some (some ((none,_),(rest,used))) =>
    unless used == 6 && rest == unread do
      throw (IO.userError "bounded rejection lost its unused suffix")
  | _ => throw (IO.userError "out-of-range six-bit slot did not give bounded rejection")
  unless (LabelledSurplusDraw.draw A w owners 1 (List.replicate 5 false)).isSome &&
      (LabelledSurplusDraw.draw A w owners 1 (List.replicate 5 false)).join.isNone &&
      (LabelledSurplusDraw.draw A w inconsistent 1 accepted).isNone do
    throw (IO.userError "exhaustion and bad labeling lost their distinct optional outcomes")
  IO.println "PASS bounded rejection, literal exhaustion and inconsistent labels have distinct outcomes"
  let A₀ : Adjacency 0 := ⟨#[], rfl⟩
  let w₀ : RationalEdgeThresholds.Weights 0 := ⟨#[], rfl⟩
  let noLabels : Fin 0 → Fin 0 := id
  match LabelledSurplusDraw.draw A₀ w₀ noLabels 2 unread with
  | some (some ((none, fee), (rest, used))) =>
    unless fee == BinaryFamilySampler.listCharge 0 && rest == unread && used == 0 do
      throw (IO.userError "empty family changed the fee or tape")
  | _ => throw (IO.userError "empty family lost the established bounded rejection")
  IO.println "PASS selected-slot draw preserves empty-family rejection, fee and zero tape consumption"
