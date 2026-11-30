import DirectedFlowCutGap.AddressedClosedPortLayoutRounding
import DirectedFlowCutGap.MeasuredVertexReplicaPreparation
import DirectedFlowCutGap.MeasuredHeavyResidual

/-! Both rounding modes use measured preparation. In the size mode the
original heavy residual is also built through measured retained-index reads. -/
namespace DirectedFlowCutGap.AddressedMeasuredReplicaRounding

open Polynomial
open AddressedVertexRounding (Runner)
open AddressedClosedPortLayoutRounding (runWithSurvivorPreparation)
open BinaryUniformChainControl (materializeClosed)
open AddressedCompactIntegerCutoff (runBinary)

def run : Runner :=
  PaidVertexRounding.runnerUsingMeasuredPreparation MeasuredVertexReplicaPreparation.prepare
    MeasuredHeavyResidual.prepare materializeClosed runBinary

theorem run_charge {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : EncodedUnitCostReplication.Input n) (tape : BinaryArithmetic.Bits) :
    ∃ fee ≤ MeasuredVertexReplicaPreparation.budget n+MeasuredHeavyResidual.budget n,
      run mode T D tape=((runWithSurvivorPreparation mode T D tape).1,(runWithSurvivorPreparation mode T D tape).2+fee) :=
  PaidVertexRounding.runnerUsingMeasuredPreparation_charge MeasuredVertexReplicaPreparation.prepare
    BinaryPortPreparation.prepareAndReduceMeasuredSurvivors MeasuredHeavyResidual.prepare
    (fun n => MeasuredVertexReplicaPreparation.budget n) (fun n => MeasuredHeavyResidual.budget n)
    (fun _ _ => MeasuredVertexReplicaPreparation.budget_mono) MeasuredVertexReplicaPreparation.prepare_charge
    MeasuredHeavyResidual.prepare_charge materializeClosed runBinary mode T D tape

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  obtain ⟨_,_,same⟩ := run_charge mode T D tape
  change (run mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_observe mode T D tape

theorem run_accounted : Runner.Accounted run := by
  intro n mode T D tape out reached
  obtain ⟨fee,_,same⟩ := run_charge mode T D tape
  change (run mode T D tape).1=some out at reached
  change out.paid ≤ (run mode T D tape).2
  rw [same] at reached ⊢
  exact (AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_accounted mode T D tape reached).trans
    (Nat.le_add_right _ fee)

theorem run_polynomial : Runner.PolynomialWork run := by
  obtain ⟨base,paid⟩ := AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_polynomial
  refine ⟨base+(MeasuredVertexReplicaPreparation.budget X+MeasuredHeavyResidual.budget X),?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,bound,same⟩ := run_charge mode T D tape
  change (run mode T D tape).2 ≤ _
  rw [same,eval_add,eval_add,MeasuredVertexReplicaPreparation.budget_eval,MeasuredHeavyResidual.budget_eval,eval_X]
  exact Nat.add_le_add (paid dimension trials width mode D fits tape)
    (bound.trans (Nat.add_le_add (MeasuredVertexReplicaPreparation.budget_mono dimension)
      (MeasuredHeavyResidual.budget_mono dimension)))

end DirectedFlowCutGap.AddressedMeasuredReplicaRounding
