import DirectedFlowCutGap.DispatchBitCountersAmortized
import DirectedFlowCutGap.CheckedFuelNatural
import DirectedFlowCutGap.ReservedTypedCollector

/-! Keep the binary fuel allowance from the original serialized input.
Fuel construction and the elapsed-tick counter have a separate ledger. -/
namespace DirectedFlowCutGap.DispatchSourceCountersAmortized

open BinaryArithmetic DispatchCore Polynomial

def run {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat)
    (pc : Fin slots) (source : Bits) : (Run slots × Nat) × Nat :=
  let fuel := CheckedFuelWords.make source
  let installed := BitProgramTable.install table
  DispatchBitCountersAmortized.drive (ReservedTypedCollector.phases installed.1 threshold) fuel.1
    (initial pc source) [] [] installed.2 fuel.2

theorem run_value {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat)
    (pc : Fin slots) (source : Bits) :
    (run table threshold pc source).1 =
      ReservedTypedCollector.run table threshold (CheckedFuelNatural.make source).1 pc source := by
  unfold run
  rw [DispatchBitCountersAmortized.drive_matches,CheckedFuelWords.make_value,← CheckedFuelNatural.make_value]
  rfl

noncomputable def controlPolynomial : Polynomial Nat :=
  let fuel := PhysicalSourceDispatch.instructionPolynomial+1
  let width := C CheckedFuelWords.widthFactor*(X+1)
  C (12+CheckedFuelWords.workFactor)*(X+1)^2+
    36*fuel+16*width+8+16*(width+1)^2

theorem run_counters_paid {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat)
    (pc : Fin slots) (source : Bits) :
    (run table threshold pc source).2 ≤ controlPolynomial.eval source.length := by
  let fuel := CheckedFuelWords.make source
  let installed := BitProgramTable.install table
  let width := CheckedFuelWords.widthFactor*(source.length+1)
  have read := CheckedFuelWords.make_width source
  have setup := CheckedFuelWords.make_work source
  rw [CheckedFuelWords.budget_factor] at setup
  change fuel.2 ≤ (12+CheckedFuelWords.workFactor)*(source.length+1)^2 at setup
  have shorter : value fuel.1 < 2^width :=
    (value_lt fuel.1).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) read)
  have counted := DispatchBitCountersAmortized.drive_counters_amortized
    (ReservedTypedCollector.phases installed.1 threshold) fuel.1 (initial pc source) [] []
    installed.2 fuel.2 width width read (Nat.zero_le _) (by simpa [value] using shorter)
  have zeros : fuel.1.count false ≤ width := (List.count_le_length (a := false) (l := fuel.1)).trans read
  have same : (PhysicalSourceDispatch.instructionPolynomial+1).eval source.length = value fuel.1 :=
    (CheckedFuelWords.make_value source).symm
  unfold controlPolynomial
  simp only [eval_add,eval_mul,eval_pow,eval_ofNat,eval_C,eval_X,eval_one] at same ⊢
  rw [same]
  simp only [DispatchBitCountersAmortized.potential,List.count_nil,Nat.mul_zero,Nat.add_zero] at counted
  apply counted.trans
  change _ ≤ _ + 36*value fuel.1+16*width+8+16*(width+1)^2
  omega

theorem run_paid {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ pc source, (run table threshold pc source).1.2+
      (run table threshold pc source).2 ≤ p.eval source.length := by
  obtain ⟨prior,paid⟩ := ReservedTypedCollector.run_paid table positive
  refine ⟨prior.comp (PhysicalSourceDispatch.instructionPolynomial+1)+controlPolynomial,?_⟩
  intro pc source
  rw [run_value,CheckedFuelNatural.make_value]
  simp only [eval_add,eval_comp]
  exact Nat.add_le_add (paid _ pc source) (run_counters_paid table threshold pc source)

end DirectedFlowCutGap.DispatchSourceCountersAmortized
