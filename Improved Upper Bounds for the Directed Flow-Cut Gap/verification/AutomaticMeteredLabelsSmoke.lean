import DirectedFlowCutGap.AutomaticMeteredLabels

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic

def main : IO Unit := do
  let A : Adjacency 6 := Vector.ofFn fun s => Vector.ofFn fun t =>
    decide ((s,t) = (1,0) ∨ (s,t) = (2,1) ∨ (s,t) = (4,3))
  let high : Fraction := ⟨(5 : Nat).bits, (4 : Nat).bits, by decide⟩
  let low : Fraction := ⟨(1 : Nat).bits, (10 : Nat).bits, by decide⟩
  let zero : Fraction := ⟨[], [true], by decide⟩
  let w : RationalEdgeThresholds.Weights 6 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if (s,t) = (1,0) then high else if (s,t) = (4,3) then low else zero
  let grouped := AutomaticWeakLabels.derive A
  unless grouped.1.toList == [0,0,0,3,3,5] &&
      RationalEdgeThresholds.far A w (1,0) do
    throw (IO.userError "weak labels lost a reverse or zero-weight arc, or an isolated vertex")
  let suffix := [true,false,true,false]
  let tape := List.replicate (FairBitWords.width 12) false ++ suffix
  let source := MeasuredRescaleWire.encode A w
  let result := AutomaticMeteredLabels.draw source 1 tape
  match result.1 with
  | some ⟨6,some ((some cut,_),(rest,used))⟩ =>
    unless cut.card == 1 && decide ((1,0) ∈ cut) && rest == suffix && used == FairBitWords.width 12 do
      throw (IO.userError "automatic labels changed the original cut or suffix")
  | _ => throw (IO.userError "automatic weak label route refused its original frame")
  IO.println s!"PASS automatic weak labels 0,0,0,3,3,5 include the zero arc, cut and suffix 1010, charge {result.2}"
