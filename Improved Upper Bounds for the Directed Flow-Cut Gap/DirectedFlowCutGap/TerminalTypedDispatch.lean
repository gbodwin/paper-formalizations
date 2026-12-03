import DirectedFlowCutGap.TotalTypedDispatch

/-! Execute the checked typed dispatcher for callers that only read its
terminal state. The chosen collector ignores elapsed ticks, so neither
counter updates nor accumulated events are needed to determine the result. -/
namespace DirectedFlowCutGap.TerminalTypedDispatch

open DispatchCore (Instruction State Run Stop Event initial step)
open CheckedCompactionLayout (Payload prepare drive)

def Next {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : State slots → Option (Payload slots)) (next current : State slots) : Prop :=
  ∃ emitted, step program (prepare propose current) = .advanced next emitted

abbrev Ready {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : State slots → Option (Payload slots)) :=
  {current : State slots // Acc (Next program propose) current}

private theorem liftAccess {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : State slots → Option (Payload slots))
    {current : State slots} (reaches : Acc (Next program propose) current) :
    ∀ witness : Acc (Next program propose) current,
      Acc (fun u v : Ready program propose => Next program propose u.1 v.1) ⟨current,witness⟩ := by
  induction reaches with
  | intro point _ ih =>
    intro witness
    exact .intro _ (fun next transition => ih next.1 transition next.2)

instance {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : State slots → Option (Payload slots)) : WellFoundedRelation (Ready program propose) :=
  ⟨fun u v => Next program propose u.1 v.1,
    ⟨fun current => liftAccess program propose current.2 current.2⟩⟩

def run {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : State slots → Option (Payload slots)) (ready : Ready program propose) : State slots × Stop :=
  match observed : step program (prepare propose ready.1) with
  | .finished reason final => (final,reason)
  | .advanced next event =>
    let advanced : Next program propose next ready.1 := ⟨event,observed⟩
    run program propose ⟨next,ready.2.inv advanced⟩
termination_by ready
decreasing_by exact advanced

private def append (event : Option Event) (seen : List Event) : List Event :=
  match event with
  | none => seen
  | some value => value::seen

theorem ready_of_drive {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : State slots → Option (Payload slots)) (fuel : Nat)
    (state : State slots) (seen : List Event) (ticks : Nat)
    (terminates : (drive program (fun _ => propose) fuel state seen ticks).reason ≠ .fuel) :
    Acc (Next program propose) state := by
  induction fuel generalizing state seen ticks with
  | zero => exact False.elim (terminates rfl)
  | succ fuel ih =>
    refine .intro _ ?_
    intro next transition
    obtain ⟨event,reached⟩ := transition
    simp only [drive,reached] at terminates
    exact ih next (append event seen) (ticks+1) (by cases event <;> exact terminates)

private def terminal {slots : Nat} (prior : Run slots) : State slots × Stop := (prior.state,prior.reason)

theorem run_matches {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : State slots → Option (Payload slots))
    (fuel : Nat) (ready : Ready program propose) (seen : List Event) (ticks : Nat)
    (terminates : (drive program (fun _ => propose) fuel ready.1 seen ticks).reason ≠ .fuel) :
    run program propose ready = terminal (drive program (fun _ => propose) fuel ready.1 seen ticks) := by
  induction fuel generalizing ready seen ticks with
  | zero => exact False.elim (terminates rfl)
  | succ fuel ih =>
    rw [run]
    split
    · rename_i reason final reached
      simp only [drive,reached,terminal]
    · rename_i next event reached
      have advanced : Next program propose next ready.1 := ⟨event,reached⟩
      let continued : Ready program propose := ⟨next,ready.2.inv advanced⟩
      have stops : (drive program (fun _ => propose) fuel continued.1 (append event seen) (ticks+1)).reason ≠
          .fuel := by
        cases event <;> simpa only [continued,append,drive,reached] using terminates
      have old : drive program (fun _ => propose) (fuel+1) ready.1 seen ticks =
          drive program (fun _ => propose) fuel continued.1 (append event seen) (ticks+1) := by
        cases event <;> simp only [continued,append,drive,reached]
      exact (ih continued _ _ stops).trans (congrArg terminal old.symm)

private theorem stops {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D)
    (table : Vector (Instruction 13384) 13384) (correct : table.get = PhysicalCanonicalChecked.program) :
    (drive table.get (fun _ => CheckedCompactDispatch.propose threshold 0)
      (PhysicalSourceDispatch.steps D+1) (initial (PhysicalSourceDispatch.parseLabel 48) source) [] 0).reason ≠ .fuel := by
  rw [correct,isInput]
  change (PhysicalCanonicalChecked.run threshold D).reason ≠ .fuel
  rw [(PhysicalCanonicalChecked.complete D positive).1]
  decide

def withTable {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D)
    (table : Vector (Instruction 13384) 13384) (correct : table.get = PhysicalCanonicalChecked.program) :
    State 13384 × Stop :=
  let pc := PhysicalSourceDispatch.parseLabel 48
  let propose := CheckedCompactDispatch.propose threshold 0
  let ready := ready_of_drive table.get propose (PhysicalSourceDispatch.steps D+1) (initial pc source) [] 0
    (stops D positive source isInput table correct)
  run table.get propose ⟨initial pc source,ready⟩

set_option maxRecDepth 4096 in
attribute [local irreducible] PhysicalSourceDispatch.steps PhysicalSourceDispatch.input in
theorem withTable_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D)
    (table : Vector (Instruction 13384) 13384) (correct : table.get = PhysicalCanonicalChecked.program) :
    withTable D positive source isInput table correct =
      ((PhysicalCanonicalChecked.run threshold D).state,(PhysicalCanonicalChecked.run threshold D).reason) := by
  unfold withTable
  rw [run_matches _ _ (PhysicalSourceDispatch.steps D+1) _ [] 0]
  · dsimp only
    rw [correct,isInput]
    rfl
  · exact stops D positive source isInput table correct

end DirectedFlowCutGap.TerminalTypedDispatch
