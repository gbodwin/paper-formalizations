import DirectedFlowCutGap.AddressedClosedPortLayoutRounding
import DirectedFlowCutGap.MeasuredVertexReplicaPreparation
import DirectedFlowCutGap.AddressedHeapHeavyResidual

/-! Both rounding modes use measured cost replicas. The size mode can use
either measured typed reads or addressed reads of the original adjacency. -/
namespace DirectedFlowCutGap.AddressedMeasuredReplicaRounding

open Polynomial
open AddressedVertexRounding (Runner)
open AddressedClosedPortLayoutRounding (runWithSurvivorPreparation)
open BinaryUniformChainControl (materializeClosed)
open AddressedCompactIntegerCutoff (runBinary)
open PaidVertexRounding (MeasuredResidual)
open EncodedUnitCostReplication (Input)

def ResidualCharge (residual : MeasuredResidual) (bound : ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (D : Input n), ∃ fee ≤ bound n, residual D=(BinaryHeavyPreparation.prepare D,fee)

def runUsingResidual (residual : MeasuredResidual) : Runner :=
  PaidVertexRounding.runnerUsingMeasuredPreparation MeasuredVertexReplicaPreparation.prepare
    residual materializeClosed runBinary

theorem runUsingResidual_charge (residual : MeasuredResidual) (bound : ℕ → ℕ)
    (correct : ResidualCharge residual bound) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : BinaryArithmetic.Bits) :
    ∃ fee ≤ MeasuredVertexReplicaPreparation.budget n+bound n,
      runUsingResidual residual mode T D tape=
        ((runWithSurvivorPreparation mode T D tape).1,(runWithSurvivorPreparation mode T D tape).2+fee) :=
  PaidVertexRounding.runnerUsingMeasuredPreparation_charge MeasuredVertexReplicaPreparation.prepare
    BinaryPortPreparation.prepareAndReduceMeasuredSurvivors residual
    (fun n => MeasuredVertexReplicaPreparation.budget n) bound
    (fun _ _ => MeasuredVertexReplicaPreparation.budget_mono) MeasuredVertexReplicaPreparation.prepare_charge
    correct materializeClosed runBinary mode T D tape

theorem runUsingResidual_observe (residual : MeasuredResidual) (bound : ℕ → ℕ)
    (correct : ResidualCharge residual bound) : Runner.Sound (runUsingResidual residual) := by
  intro n mode T D tape
  obtain ⟨_,_,same⟩ := runUsingResidual_charge residual bound correct mode T D tape
  change (runUsingResidual residual mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_observe mode T D tape

theorem runUsingResidual_accounted (residual : MeasuredResidual) (bound : ℕ → ℕ)
    (correct : ResidualCharge residual bound) : Runner.Accounted (runUsingResidual residual) := by
  intro n mode T D tape out reached
  obtain ⟨fee,_,same⟩ := runUsingResidual_charge residual bound correct mode T D tape
  change (runUsingResidual residual mode T D tape).1=some out at reached
  change out.paid ≤ (runUsingResidual residual mode T D tape).2
  rw [same] at reached ⊢
  exact (AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_accounted mode T D tape reached).trans
    (Nat.le_add_right _ fee)

theorem runUsingResidual_polynomial (residual : MeasuredResidual) (bound : ℕ → ℕ)
    (correct : ResidualCharge residual bound) (heavyCap : Polynomial ℕ)
    (larger : ∀ {n B : ℕ}, n ≤ B → bound n ≤ heavyCap.eval B) : Runner.PolynomialWork (runUsingResidual residual) := by
  obtain ⟨base,paid⟩ := AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_polynomial
  refine ⟨base+(MeasuredVertexReplicaPreparation.budget X+heavyCap),?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,work,same⟩ := runUsingResidual_charge residual bound correct mode T D tape
  change (runUsingResidual residual mode T D tape).2 ≤ _
  rw [same,eval_add,eval_add,MeasuredVertexReplicaPreparation.budget_eval,eval_X]
  exact Nat.add_le_add (paid dimension trials width mode D fits tape)
    (work.trans (Nat.add_le_add (MeasuredVertexReplicaPreparation.budget_mono dimension) (larger dimension)))

def run : Runner := runUsingResidual MeasuredHeavyResidual.prepare

theorem run_charge {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : BinaryArithmetic.Bits) :
    ∃ fee ≤ MeasuredVertexReplicaPreparation.budget n+MeasuredHeavyResidual.budget n,
      run mode T D tape=((runWithSurvivorPreparation mode T D tape).1,(runWithSurvivorPreparation mode T D tape).2+fee) :=
  runUsingResidual_charge MeasuredHeavyResidual.prepare _ MeasuredHeavyResidual.prepare_charge mode T D tape

theorem run_observe : Runner.Sound run :=
  runUsingResidual_observe MeasuredHeavyResidual.prepare _ MeasuredHeavyResidual.prepare_charge

theorem run_accounted : Runner.Accounted run :=
  runUsingResidual_accounted MeasuredHeavyResidual.prepare _ MeasuredHeavyResidual.prepare_charge

theorem run_polynomial : Runner.PolynomialWork run :=
  runUsingResidual_polynomial MeasuredHeavyResidual.prepare _ MeasuredHeavyResidual.prepare_charge
    (MeasuredHeavyResidual.budget X) (fun h => by
      rw [MeasuredHeavyResidual.budget_eval,eval_X]
      exact MeasuredHeavyResidual.budget_mono h)

def runWithAddressedHeavy : Runner := runUsingResidual AddressedHeapHeavyResidual.prepare

theorem runWithAddressedHeavy_observe : Runner.Sound runWithAddressedHeavy :=
  runUsingResidual_observe AddressedHeapHeavyResidual.prepare _ AddressedHeapHeavyResidual.prepare_charge

theorem runWithAddressedHeavy_accounted : Runner.Accounted runWithAddressedHeavy :=
  runUsingResidual_accounted AddressedHeapHeavyResidual.prepare _ AddressedHeapHeavyResidual.prepare_charge

theorem runWithAddressedHeavy_polynomial : Runner.PolynomialWork runWithAddressedHeavy :=
  runUsingResidual_polynomial AddressedHeapHeavyResidual.prepare _ AddressedHeapHeavyResidual.prepare_charge
    (AddressedHeapHeavyResidual.budget X) (fun h => by
      rw [AddressedHeapHeavyResidual.budget_eval,eval_X]
      exact AddressedHeapHeavyResidual.budget_mono h)

end DirectedFlowCutGap.AddressedMeasuredReplicaRounding
