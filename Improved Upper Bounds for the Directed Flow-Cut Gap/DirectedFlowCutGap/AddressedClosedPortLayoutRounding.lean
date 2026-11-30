import DirectedFlowCutGap.AddressedClosedPortRounding


/-! Both vertex rounding modes use retained original adjacency and removal-mask
fields for port preparation and measured label and mask reads for the weighted
vertex pullback. -/
namespace DirectedFlowCutGap.AddressedClosedPortLayoutRounding

open Polynomial
open AddressedVertexRounding (Runner)
open BinaryUniformChainControl (materializeClosed materializeClosed_value materializeClosed_paid closedBudget)
open AddressedCompactIntegerCutoff (runBinary)

def run : Runner := PaidVertexRounding.runnerUsingClosedLayoutPullbacks materializeClosed runBinary

private theorem run_charge {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : EncodedUnitCostReplication.Input n) (tape : BinaryArithmetic.Bits) :
    let old := PaidVertexRounding.runnerUsingClosedLayout materializeClosed runBinary mode T D tape
    ∃ fee ≤ MeasuredVertexPullbacks.budget n, run mode T D tape=(old.1,old.2+fee) :=
  PaidVertexRounding.runnerUsingClosedLayoutPullbacks_charge materializeClosed runBinary mode T D tape

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  obtain ⟨_,_,same⟩ := run_charge mode T D tape
  have compared := PaidVertexRounding.runnerUsingClosedLayout_refines materializeClosed runBinary mode T D tape
  change (run mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact compared.1.trans (AddressedClosedPortRounding.run_observe mode T D tape)

theorem result_paid : Runner.Accounted run := by
  intro n mode T D tape out reached
  obtain ⟨fee,_,same⟩ := run_charge mode T D tape
  change (run mode T D tape).1=some out at reached
  change out.paid ≤ (run mode T D tape).2
  rw [same] at reached ⊢
  have paid := PaidVertexRounding.runnerUsingClosedLayout_accounted materializeClosed closedBudget materializeClosed_value
    materializeClosed_paid runBinary (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)
    mode T D tape reached
  exact paid.trans (Nat.le_add_right _ fee)

theorem polynomial_bound : Runner.PolynomialWork run := by
  obtain ⟨base,base_paid⟩ := AddressedClosedPortRounding.polynomial_bound
  refine ⟨base+ClosedPortInputLayout.budget X+MeasuredVertexPullbacks.budget X,?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,paid,same⟩ := run_charge mode T D tape
  have compared := PaidVertexRounding.runnerUsingClosedLayout_refines materializeClosed runBinary mode T D tape
  have work := base_paid dimension trials width mode D fits tape
  have added := ClosedPortInputLayout.budget_mono dimension
  change (run mode T D tape).2 ≤ _
  rw [same,eval_add,eval_add,ClosedPortInputLayout.budget_eval,MeasuredVertexPullbacks.budget_eval,eval_X]
  exact Nat.add_le_add (compared.2.trans (Nat.add_le_add work added))
    (paid.trans (MeasuredVertexPullbacks.budget_mono dimension))

def runFinal : Runner := PaidVertexRounding.runnerUsingClosedLayoutFinal materializeClosed runBinary

private theorem runFinal_charge {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : EncodedUnitCostReplication.Input n) (tape : BinaryArithmetic.Bits) :
    ∃ fee ≤ MeasuredFinalPullbacks.budget n,
      runFinal mode T D tape=((run mode T D tape).1,(run mode T D tape).2+fee) :=
  PaidVertexRounding.runnerUsingClosedLayoutFinal_charge materializeClosed materializeClosed_value runBinary mode T D tape

theorem runFinal_observe : Runner.Sound runFinal := by
  intro n mode T D tape
  obtain ⟨_,_,same⟩ := runFinal_charge mode T D tape
  change (runFinal mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact run_observe mode T D tape

theorem runFinal_result_paid : Runner.Accounted runFinal := by
  intro n mode T D tape out reached
  obtain ⟨fee,_,same⟩ := runFinal_charge mode T D tape
  change (runFinal mode T D tape).1=some out at reached
  change out.paid ≤ (runFinal mode T D tape).2
  rw [same] at reached ⊢
  exact (result_paid mode T D tape reached).trans (Nat.le_add_right _ fee)

theorem runFinal_polynomial_bound : Runner.PolynomialWork runFinal := by
  obtain ⟨base,paid⟩ := polynomial_bound
  refine ⟨base+MeasuredFinalPullbacks.budget X,?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,feeBound,same⟩ := runFinal_charge mode T D tape
  change (runFinal mode T D tape).2 ≤ _
  rw [same,eval_add,MeasuredFinalPullbacks.budget_eval,eval_X]
  exact Nat.add_le_add (paid dimension trials width mode D fits tape)
    (feeBound.trans (MeasuredFinalPullbacks.budget_mono dimension))

def runWithSurvivorPreparation : Runner := PaidVertexRounding.runnerUsingSurvivorPreparation materializeClosed runBinary

private theorem runWithSurvivorPreparation_charge {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : EncodedUnitCostReplication.Input n) (tape : BinaryArithmetic.Bits) :
    ∃ fee ≤ MeasuredSurvivorPreparation.budget n,
      runWithSurvivorPreparation mode T D tape=((runFinal mode T D tape).1,(runFinal mode T D tape).2+fee) :=
  PaidVertexRounding.runnerUsingSurvivorPreparation_charge materializeClosed runBinary mode T D tape

theorem runWithSurvivorPreparation_observe : Runner.Sound runWithSurvivorPreparation := by
  intro n mode T D tape
  obtain ⟨_,_,same⟩ := runWithSurvivorPreparation_charge mode T D tape
  change (runWithSurvivorPreparation mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact runFinal_observe mode T D tape

theorem runWithSurvivorPreparation_accounted : Runner.Accounted runWithSurvivorPreparation := by
  intro n mode T D tape out reached
  obtain ⟨fee,_,same⟩ := runWithSurvivorPreparation_charge mode T D tape
  change (runWithSurvivorPreparation mode T D tape).1=some out at reached
  change out.paid ≤ (runWithSurvivorPreparation mode T D tape).2
  rw [same] at reached ⊢
  exact (runFinal_result_paid mode T D tape reached).trans (Nat.le_add_right _ fee)

theorem runWithSurvivorPreparation_polynomial : Runner.PolynomialWork runWithSurvivorPreparation := by
  obtain ⟨base,paid⟩ := runFinal_polynomial_bound
  refine ⟨base+MeasuredSurvivorPreparation.budget X,?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,feeBound,same⟩ := runWithSurvivorPreparation_charge mode T D tape
  change (runWithSurvivorPreparation mode T D tape).2 ≤ _
  rw [same,eval_add,MeasuredSurvivorPreparation.budget_eval,eval_X]
  exact Nat.add_le_add (paid dimension trials width mode D fits tape)
    (feeBound.trans (MeasuredSurvivorPreparation.budget_mono dimension))

end DirectedFlowCutGap.AddressedClosedPortLayoutRounding
