import DirectedFlowCutGap.HeapSizedFractionalReached
import DirectedFlowCutGap.FuelReservedDispatch
import DirectedFlowCutGap.CheckedFuelNatural

/-! Compose the verified terminal plan reader with the established
reservation without using the reservation value as a read limit. -/
namespace DirectedFlowCutGap.HeapSizedFractionalPlan

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open Polynomial

private theorem ready_heap_for {slots threshold : Nat} (program : Fin slots → DispatchCore.Instruction slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : Bits) :
    let r := CheckedCompactDispatch.run program threshold fuel (DispatchCore.initial pc source)
    RelocatedRecordRead.Fits r.state.heap fuel ∧ r.state.registers.d ≤ fuel := by
  dsimp only
  have extent := (CheckedCompactFootprint.initial_run_space program threshold fuel pc source).1
  have safe := CheckedDispatchWidths.drive_safe program positive fuel
    (Or.inl (CheckedEmptyHeapStart.initial_cold pc source)) [] 0
  obtain ⟨roots,_,fields⟩ := CheckedDispatchWidths.fitted safe extent
  exact ⟨⟨extent,fields⟩,Nat.le_of_lt_succ (roots .r3)⟩

attribute [local irreducible] PhysicalSourceDispatch.steps PhysicalSourceDispatch.input in
private theorem ready_heap {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold) :
    let r := PhysicalCanonicalChecked.run threshold D
    let limit := PhysicalSourceDispatch.steps D+1
    RelocatedRecordRead.Fits r.state.heap limit ∧ r.state.registers.d ≤ limit :=
  ready_heap_for PhysicalCanonicalChecked.program positive (PhysicalSourceDispatch.steps D+1)
    (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D)

private theorem size_input {n : Nat} (D : BinaryFractionalGuesses.Input n) :
    n ≤ (PhysicalSourceDispatch.input D).length := by
  simpa only [PhysicalSourceDispatch.input,SourcePacking.encode] using
    (SourcePacking.input_metrics D.costs D.adjacency D.demands).1

private def addReservation {A : Type} (answer : Read A) (fee : Nat) : Read A :=
  (answer.1,answer.2+fee)

private theorem addReservation_value {A : Type} (answer : Read A) (fee : Nat) :
    (addReservation answer fee).1 = answer.1 := rfl

private theorem addReservation_fee {A : Type} (answer : Read A) (fee : Nat) :
    (addReservation answer fee).2 = answer.2+fee := rfl

/-- Include the existing upper reservation for the dispatched run. The live
heap traversal does not use the value of this allowance. -/
def paid {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold)
    (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) : Read (Plan n) :=
  let allowance := CheckedFuelNatural.make source
  addReservation (reached D positive source isInput)
    (allowance.2+FuelReservedDispatch.budget 13384 threshold allowance.1)

attribute [local irreducible] reached CheckedFuelNatural.make BinaryFractionalGuesses.solveInput in
theorem paid_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold)
    (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    (paid D positive source isInput).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  rw [paid,addReservation_value]
  exact reached_value D positive source isInput

attribute [local irreducible] PhysicalCanonicalChecked.run PhysicalSourceDispatch.input in
private theorem reached_fee {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (original : source = PhysicalSourceDispatch.input D) :
    let cap := PhysicalSourceDispatch.instructionPolynomial+1
    (reached D positive source original).2 ≤
      RelocatedReadPlan.copiedReadWork source.length (cap.eval source.length) (cap.eval source.length) := by
  dsimp only
  let cap := PhysicalSourceDispatch.instructionPolynomial+1
  let limit := PhysicalSourceDispatch.steps D+1
  have nCap : n ≤ source.length := by rw [original]; exact size_input D
  have fits := ready_heap D positive
  have readback := HeapSizedPlanRead.read_paid n fits.1 fits.2
  have wider : limit ≤ cap.eval source.length := by
    change _ ≤ (PhysicalSourceDispatch.instructionPolynomial+1).eval source.length
    rw [eval_add,eval_one,original]
    exact Nat.add_le_add_right (PhysicalSourceDispatch.steps_polynomial D) 1
  rw [reached_readback]
  exact readback.trans (RelocatedReadPlan.copiedReadWork_mono nCap wider (fits.1.extent.trans wider))

attribute [local irreducible] reached CheckedFuelNatural.make PhysicalSourceDispatch.input in
theorem paid_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n)
      (source : Bits) (isInput : source = PhysicalSourceDispatch.input D),
      (paid D positive source isInput).2 ≤ p.eval source.length := by
  let cap := PhysicalSourceDispatch.instructionPolynomial+1
  refine ⟨RelocatedReadPlan.copiedReadWork X cap cap+
    CheckedFuelNatural.budget+(FuelReservedDispatch.budgetPolynomial 13384 threshold).comp cap,?_⟩
  intro n D source original
  have readback := reached_fee D positive source original
  have allowance := CheckedFuelNatural.make_work source
  have equals : (CheckedFuelNatural.make source).1 = cap.eval source.length := CheckedFuelNatural.make_value source
  rw [paid]
  rw [addReservation_fee,← Nat.add_assoc]
  simp only [eval_add,eval_X,eval_comp,RelocatedReadPlan.copiedReadWork_eval,FuelReservedDispatch.budget_eval,equals]
  exact Nat.add_le_add_right (Nat.add_le_add readback allowance) _

end DirectedFlowCutGap.HeapSizedFractionalPlan
