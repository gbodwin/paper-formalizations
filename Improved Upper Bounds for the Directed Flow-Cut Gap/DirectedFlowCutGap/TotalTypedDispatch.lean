import DirectedFlowCutGap.CheckedLargerFuel

/-! The checked typed dispatcher can use a prior termination proof
in place of a fuel counter. The kernel checks that proof and Lean erases
it from execution. -/
namespace DirectedFlowCutGap.TotalTypedDispatch

open DispatchCore (Instruction State Run Stop Event initial step)
open CheckedCompactionLayout (Payload prepare drive)

abbrev Snapshot (slots : Nat) := State slots × Nat

def Next {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots))
    (next current : Snapshot slots) : Prop :=
  ∃ emitted, step program (prepare (propose current.2) current.1) = .advanced next.1 emitted ∧
    next.2 = current.2+1

abbrev Ready {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots)) :=
  {current : Snapshot slots // Acc (Next program propose) current}

private theorem lift_access {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots))
    {current : Snapshot slots} (reaches : Acc (Next program propose) current) :
    ∀ witness : Acc (Next program propose) current,
      Acc (fun u v : Ready program propose => Next program propose u.1 v.1) ⟨current,witness⟩ := by
  induction reaches with
  | intro point _ ih =>
    intro witness
    exact .intro _ (fun next transition => ih next.1 transition next.2)

instance {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots)) : WellFoundedRelation (Ready program propose) :=
  ⟨fun u v => Next program propose u.1 v.1,
    ⟨fun current => lift_access program propose current.2 current.2⟩⟩

private def addEvent (event : Option Event) (seen : List Event) : List Event :=
  match event with
  | none => seen
  | some item => item::seen

def run {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots))
    (ready : Ready program propose) (seen : List Event) : Run slots :=
  match observed : step program (prepare (propose ready.1.2) ready.1.1) with
  | .finished reason final => ⟨final,reason,seen,ready.1.2⟩
  | .advanced next event =>
    let advanced : Next program propose (next,ready.1.2+1) ready.1 := ⟨event,observed,rfl⟩
    run program propose ⟨(next,ready.1.2+1),ready.2.inv advanced⟩ (addEvent event seen)
termination_by ready
decreasing_by exact advanced

theorem ready_of_drive {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots)) (fuel : Nat)
    (state : State slots) (seen : List Event) (ticks : Nat)
    (found : (drive program propose fuel state seen ticks).reason ≠ .fuel) :
    Acc (Next program propose) (state,ticks) := by
  induction fuel generalizing state seen ticks with
  | zero => exact False.elim (found rfl)
  | succ fuel ih =>
    refine .intro _ ?_
    rintro ⟨next,nextTicks⟩ reached
    obtain ⟨event,advanced,tickEq⟩ := reached
    change step program (prepare (propose ticks) state) = .advanced next event at advanced
    change nextTicks = ticks+1 at tickEq
    subst nextTicks
    simp only [drive,advanced] at found
    exact ih next (addEvent event seen) (ticks+1) (by cases event <;> exact found)

theorem run_matches {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots))
    (fuel : Nat) (ready : Ready program propose) (seen : List Event)
    (found : (drive program propose fuel ready.1.1 seen ready.1.2).reason ≠ .fuel) :
    run program propose ready seen = drive program propose fuel ready.1.1 seen ready.1.2 := by
  induction fuel generalizing ready seen with
  | zero => exact False.elim (found rfl)
  | succ fuel ih =>
    rw [run]
    split
    · rename_i why final observed
      simp only [drive,observed]
    · rename_i next event observed
      have advanced : Next program propose (next,ready.1.2+1) ready.1 := ⟨event,observed,rfl⟩
      let successor : Ready program propose := ⟨(next,ready.1.2+1),ready.2.inv advanced⟩
      have nextFound : (drive program propose fuel successor.1.1 (addEvent event seen) successor.1.2).reason ≠
          .fuel := by
        cases event <;> simpa only [successor,addEvent,drive,observed] using found
      have rightSide : drive program propose (fuel+1) ready.1.1 seen ready.1.2 =
          drive program propose fuel successor.1.1 (addEvent event seen) successor.1.2 := by
        cases event <;> simp only [successor,addEvent,drive,observed]
      exact (ih successor _ nextFound).trans rightSide.symm

private theorem canonical_stop {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat}
    (positive : 0 < threshold) :
    (PhysicalCanonicalChecked.run threshold D).reason ≠ .fuel := by
  rw [(PhysicalCanonicalChecked.complete D positive).1]
  decide

private theorem checked_stop {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat}
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    (drive PhysicalCanonicalChecked.checkedInstructions.get
      (CheckedCompactDispatch.propose threshold) (PhysicalSourceDispatch.steps D+1)
      (initial (PhysicalSourceDispatch.parseLabel 48) source) [] 0).reason ≠ .fuel := by
  rw [PhysicalCanonicalChecked.checkedInstructions_value,isInput]
  exact canonical_stop D positive

private def canonicalReady {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat}
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    Ready PhysicalCanonicalChecked.checkedInstructions.get (CheckedCompactDispatch.propose threshold) :=
  ⟨(initial (PhysicalSourceDispatch.parseLabel 48) source,0),
    ready_of_drive _ _ _ _ [] 0 (checked_stop D positive source isInput)⟩

def canonical {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat} (positive : 0 < threshold)
    (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D) : Run 13384 :=
  run _ _ (canonicalReady D positive source isInput) []

set_option maxRecDepth 4096 in
attribute [local irreducible] PhysicalCanonicalChecked.checkedInstructions PhysicalSourceDispatch.steps
  PhysicalSourceDispatch.input in
theorem canonical_value {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat}
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    canonical D positive source isInput = PhysicalCanonicalChecked.run threshold D := by
  let ready := canonicalReady D positive source isInput
  have terminal : (drive PhysicalCanonicalChecked.checkedInstructions.get
    (CheckedCompactDispatch.propose threshold) (PhysicalSourceDispatch.steps D+1) ready.1.1 [] ready.1.2).reason ≠ .fuel :=
    checked_stop D positive source isInput
  have same := run_matches _ _ (PhysicalSourceDispatch.steps D+1) ready [] terminal
  change canonical D positive source isInput = drive PhysicalCanonicalChecked.checkedInstructions.get
    (CheckedCompactDispatch.propose threshold) (PhysicalSourceDispatch.steps D+1)
    (initial (PhysicalSourceDispatch.parseLabel 48) source) [] 0 at same
  rw [same,PhysicalCanonicalChecked.checkedInstructions_value,isInput]
  rfl

def withTable {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat}
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D)
    (table : Vector (Instruction 13384) 13384) (correct : table.get = PhysicalCanonicalChecked.program) :
    Run 13384 :=
  let state := initial (PhysicalSourceDispatch.parseLabel 48) source
  let propose := CheckedCompactDispatch.propose threshold
  let stopping : (drive table.get propose (PhysicalSourceDispatch.steps D+1) state [] 0).reason ≠ .fuel := by
    rw [correct]
    change (drive PhysicalCanonicalChecked.program
      (CheckedCompactDispatch.propose threshold) (PhysicalSourceDispatch.steps D+1)
      (initial (PhysicalSourceDispatch.parseLabel 48) source) [] 0).reason ≠ .fuel
    rw [isInput]
    exact canonical_stop D positive
  run table.get propose ⟨(state,0),ready_of_drive _ _ _ _ _ _ stopping⟩ []

set_option maxRecDepth 4096 in
attribute [local irreducible] PhysicalSourceDispatch.steps PhysicalSourceDispatch.input in
theorem withTable_value {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat}
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D)
    (table : Vector (Instruction 13384) 13384) (correct : table.get = PhysicalCanonicalChecked.program) :
    withTable D positive source isInput table correct = PhysicalCanonicalChecked.run threshold D := by
  unfold withTable
  rw [run_matches _ _ (PhysicalSourceDispatch.steps D+1)]
  · dsimp only
    rw [correct,isInput]
    rfl
  · dsimp only
    rw [correct,isInput]
    exact canonical_stop D positive

theorem withTable_ticks_polynomial {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold : Nat}
    (positive : 0 < threshold) (source : BinaryArithmetic.Bits) (isInput : source = PhysicalSourceDispatch.input D)
    (table : Vector (Instruction 13384) 13384) (correct : table.get = PhysicalCanonicalChecked.program) :
    (withTable D positive source isInput table correct).ticks ≤
      PhysicalSourceDispatch.instructionPolynomial.eval source.length := by
  rw [withTable_value,isInput]
  exact (PhysicalCanonicalChecked.complete D positive).2.2.1.trans (PhysicalSourceDispatch.steps_polynomial D)

end DirectedFlowCutGap.TotalTypedDispatch
