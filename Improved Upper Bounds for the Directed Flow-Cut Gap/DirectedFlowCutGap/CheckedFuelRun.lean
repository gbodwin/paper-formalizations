import DirectedFlowCutGap.CheckedFuelNatural
import DirectedFlowCutGap.CheckedLargerFuel
import DirectedFlowCutGap.CheckedCanonicalResources

/-! Run the checked fractional dispatcher with the charged binary-computed
instruction allowance. The reached computation consumes the supplied bytes. -/
namespace DirectedFlowCutGap.CheckedFuelRun

open DispatchCore Polynomial
open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)

def measured (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  let prepared := CheckedFuelNatural.make source
  let result := CheckedCanonicalResources.measuredFromFuel n threshold prepared.1 source
  (result.1,prepared.2+result.2)

attribute [local irreducible] CheckedFuelNatural.make CheckedLargerFuel.dispatch
  BinaryFractionalGuesses.solveInput in
theorem measured_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (measured n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  let source := PhysicalSourceDispatch.input D
  let fuel := (CheckedFuelNatural.make source).1
  have enough : PhysicalSourceDispatch.steps D+1 ≤ fuel := by
    unfold fuel
    rw [CheckedFuelNatural.make_value, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.add_le_add_right (PhysicalSourceDispatch.steps_polynomial D) 1
  change (CheckedCanonicalResources.measuredFromFuel n threshold fuel source).1 = _
  calc
    _ = CheckedLargerFuel.compute threshold fuel D := by
      simpa only [CheckedLargerFuel.compute, CheckedLargerFuel.dispatch] using
        CheckedCanonicalResources.measuredFromFuel_value n threshold fuel source
    _ = _ := CheckedLargerFuel.compute_value D positive enough

theorem measured_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (measured n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  let cap := PhysicalSourceDispatch.instructionPolynomial+1
  refine ⟨CheckedFuelNatural.budget+CheckedCanonicalResources.workBound Polynomial.X cap,?_⟩
  intro n D
  let source := PhysicalSourceDispatch.input D
  let prepared := CheckedFuelNatural.make source
  have dimensions : n ≤ source.length := (SourcePacking.input_metrics D.costs D.adjacency D.demands).1
  have normalized : prepared.1 = cap.eval source.length := CheckedFuelNatural.make_value source
  have dispatch := CheckedCanonicalResources.measuredFromFuel_work n threshold prepared.1 source
  have envelope := CheckedCanonicalResources.workBound_mono dimensions (Nat.le_of_eq normalized)
  rw [Polynomial.eval_add, CheckedCanonicalResources.workBound_eval, Polynomial.eval_X]
  exact Nat.add_le_add (CheckedFuelNatural.make_work source) (dispatch.trans envelope)

end DirectedFlowCutGap.CheckedFuelRun
