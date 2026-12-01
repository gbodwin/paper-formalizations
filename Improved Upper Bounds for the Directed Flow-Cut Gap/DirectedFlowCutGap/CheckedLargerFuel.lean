import DirectedFlowCutGap.CheckedCanonicalPlan

/-! Increasing the fuel preserves a reached halt, every literal event and the
complete decoded plan. This permits a separately computed numerical bound. -/
namespace DirectedFlowCutGap.CheckedLargerFuel

open DispatchCore
open CheckedCompactionLayout (prepare drive Payload)
open PhysicalCoverReader (Plan)

theorem stopped_run {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots))
    {fuel larger : Nat} (wide : fuel ≤ larger) (s : State slots) (seen : List Event)
    (elapsed : Nat) (stop : (drive program propose fuel s seen elapsed).reason ≠ .fuel) :
    drive program propose larger s seen elapsed = drive program propose fuel s seen elapsed := by
  induction fuel generalizing larger s seen elapsed with
  | zero => exact False.elim (stop rfl)
  | succ fuel ih =>
    cases larger with
    | zero => omega
    | succ larger =>
      have nextFuel := Nat.le_of_succ_le_succ wide
      cases action : step program (prepare (propose elapsed) s) with
      | finished reason last => simp only [CheckedCompactionLayout.drive, action]
      | advanced next event =>
        simp only [CheckedCompactionLayout.drive, action] at stop ⊢
        cases event with
        | none => exact ih nextFuel next seen (elapsed+1) stop
        | some item => exact ih nextFuel next (item::seen) (elapsed+1) stop

def dispatch {n : Nat} (threshold fuel : Nat) (D : BinaryFractionalGuesses.Input n) : Run 13384 :=
  CheckedCompactDispatch.run PhysicalCanonicalChecked.program threshold fuel
    (initial (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D))

def compute {n : Nat} (threshold fuel : Nat) (D : BinaryFractionalGuesses.Input n) : Option (Plan n) :=
  let reached := dispatch threshold fuel D
  if reached.reason = .halt then RelocatedReadPlan.read n reached.state.heap fuel reached.state.registers.d
  else none

theorem dispatch_value {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold fuel : Nat}
    (positive : 0 < threshold) (wide : PhysicalSourceDispatch.steps D+1 ≤ fuel) :
    dispatch threshold fuel D = PhysicalCanonicalChecked.run threshold D := by
  have stops := (PhysicalCanonicalChecked.complete D positive).1
  have finished : (PhysicalCanonicalChecked.run threshold D).reason ≠ .fuel := by
    rw [stops]
    decide
  unfold dispatch PhysicalCanonicalChecked.run CheckedCompactDispatch.run
  exact stopped_run PhysicalCanonicalChecked.program (CheckedCompactDispatch.propose threshold) wide
    (initial (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D)) [] 0 finished

attribute [local irreducible] PhysicalSourceDispatch.steps BinaryFractionalGuesses.solveInput in
theorem compute_value {n : Nat} (D : BinaryFractionalGuesses.Input n) {threshold fuel : Nat}
    (positive : 0 < threshold) (wide : PhysicalSourceDispatch.steps D+1 ≤ fuel) :
    compute threshold fuel D = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  have stops := (PhysicalCanonicalChecked.complete D positive).1
  have standard := CheckedCanonicalPlan.compute_eq D positive
  change (if (PhysicalCanonicalChecked.run threshold D).reason = .halt then
    RelocatedReadPlan.read n (PhysicalCanonicalChecked.run threshold D).state.heap (PhysicalSourceDispatch.steps D+1)
      (PhysicalCanonicalChecked.run threshold D).state.registers.d else none) = _ at standard
  rw [ite_eq_left stops] at standard
  unfold compute
  rw [dispatch_value D positive wide, ite_eq_left stops]
  exact RelocatedReadPlan.read_mono wide standard

end DirectedFlowCutGap.CheckedLargerFuel
