import DirectedFlowCutGap.AddressedIntegerCutoff
import DirectedFlowCutGap.PaidVertexRoundingCost

/-! Run the uniform, weighted, and size reductions with the addressed
cutoff, preserving the returned mask and literal unread tape. -/
namespace DirectedFlowCutGap.AddressedVertexRounding

open BinaryArithmetic EncodedUnitCostReplication Polynomial
open PhysicalCoverAccess (Read)
open PhysicalIntegerRounding (Result)

def run {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  PaidVertexRounding.runnerUsingWithControl AddressedIntegerCutoff.runBinary mode T D tape

theorem run_observe {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    (run mode T D tape).1.map Result.observe = (PaidVertexRounding.runner mode T D tape).1.map Result.observe := by
  obtain ⟨fee,_,same⟩ := PaidVertexRounding.runner_control_charge AddressedIntegerCutoff.runBinary mode T D tape
  unfold run
  rw [same]
  exact PaidVertexRounding.runnerUsing_observe AddressedIntegerCutoff.runBinary GuardedCutoffWork.runBinary
    AddressedIntegerCutoff.binary_value mode T D tape

theorem result_paid {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : Result n} (reached : (run mode T D tape).1=some out) : out.paid ≤ (run mode T D tape).2 := by
  obtain ⟨fee,_,same⟩ := PaidVertexRounding.runner_control_charge AddressedIntegerCutoff.runBinary mode T D tape
  unfold run at reached ⊢
  rw [same] at reached ⊢
  refine (PaidVertexRounding.runnerUsing_result_paid AddressedIntegerCutoff.runBinary
    (fun T adj L bits _ seen => AddressedIntegerCutoff.result_paid T adj L bits seen)
    mode T D tape reached).trans (Nat.le_add_right _ _)

theorem polynomial_bound : ∃ q : Polynomial ℕ, ∀ {n b T y : ℕ},
    n ≤ y → T ≤ y → b ≤ y+1+PhysicalSourceDispatch.instructionPolynomial.eval y →
    ∀ (mode : ChargedVertexModes.Mode) (D : Input n), VertexReductionWidths.InputFits D b → ∀ tape,
      (run mode T D tape).2 ≤ q.eval y := by
  obtain ⟨p,base⟩ := PaidVertexRounding.polynomial_bound_using AddressedIntegerCutoff.runBinary
    AddressedIntegerCutoff.budget AddressedIntegerCutoff.binary_paid AddressedIntegerCutoff.budget_polynomial
  refine ⟨p+BinaryUniformChainControl.budget (6*(4*X^2)),?_⟩
  intro n b T y hn ht hb mode D fits tape
  obtain ⟨fee,paid,same⟩ := PaidVertexRounding.runner_control_charge AddressedIntegerCutoff.runBinary mode T D tape
  unfold run
  rw [same,eval_add,BinaryUniformChainControl.budget_eval]
  simp only [eval_mul,eval_pow,eval_ofNat,eval_X]
  have size : 6*(4*n^2) ≤ 6*(4*y^2) := by gcongr
  exact Nat.add_le_add (base hn ht hb mode D fits tape)
    (paid.trans (BinaryUniformChainControl.budget_mono size))

end DirectedFlowCutGap.AddressedVertexRounding
