import DirectedFlowCutGap.AddressedRowClosurePairedWires
import DirectedFlowCutGap.AddressedFinalProjectionWires

/-! Reuse the shortcut rows while reading the chain adjacency and both
pullbacks through addressed storage. -/
namespace DirectedFlowCutGap.AddressedShortcutProjectionRounding

open BinaryArithmetic (Bits)
open AddressedVertexRounding (Runner)
open EncodedUnitCostReplication (Input)
open AddressedCompactIntegerCutoff (runBinary)
open PhysicalIntegerRounding (Result)
open Polynomial

private abbrev prepare : PaidVertexRounding.MeasuredPreparation := AddressedRowClosurePairedWires.prepare
private abbrev residual : PaidVertexRounding.MeasuredResidual := AddressedHeapRationalResidual.prepare

private theorem preparationDimensions : PaidVertexRounding.PreparationDimensions prepare :=
  PaidVertexRounding.preparationDimensions_of_accounting AddressedRowClosurePairedWires.prepare_refines

private theorem residualSize {n : ℕ} (D : Input n) : (residual D).1.1.1.size ≤ n := by
  obtain ⟨_,fits⟩ := AddressedRationalPairedWires.finiteWidth D
  obtain ⟨_,_,same⟩ := AddressedHeapRationalResidual.prepare_charge D fits
  change (AddressedHeapRationalResidual.prepare D).1.1.1.size ≤ n
  rw [same]
  exact (BinaryHeavyPreparation.prepare_value D).symm ▸
    EncodedHeavyVertexPreparation.build_size_le D (EncodedCubeRootThreshold.threshold n)

private def withChain : Runner :=
  PaidVertexRounding.runnerUsingMeasuredPreparation prepare residual AddressedUniformChain.materialize runBinary

private def withWeightedPullbacks : Runner :=
  PaidVertexRounding.runnerUsingAddressedWeightedPullbacks prepare residual AddressedUniformChain.materialize runBinary

def run : Runner :=
  PaidVertexRounding.runnerUsingAddressedFinalPullbacks prepare residual AddressedUniformChain.materialize runBinary

def addedWork {R : Type*} [Semiring R] (n : R) : R :=
  AddressedUniformChain.budget (6*(4*n^2))+AddressedProjectionPullbacks.weightedBudget n+
    AddressedFinalPullbacks.finalBudget n

theorem addedWork_eval (n : Polynomial ℕ) (x : ℕ) :
    (addedWork n).eval x = addedWork (n.eval x) := by
  simp only [addedWork,AddressedUniformChain.budget_eval,AddressedProjectionPullbacks.weightedBudget_eval,
    AddressedFinalPullbacks.finalBudget_eval,eval_add,eval_mul,eval_pow,eval_ofNat]

theorem addedWork_mono {n m : ℕ} (fits : n ≤ m) : addedWork n ≤ addedWork m := by
  have larger : 6*(4*n^2) ≤ 6*(4*m^2) := by gcongr
  exact Nat.add_le_add
    (Nat.add_le_add (AddressedUniformChain.budget_mono larger)
      (AddressedProjectionPullbacks.weightedBudget_mono fits))
    (AddressedFinalPullbacks.finalBudget_mono fits)

private theorem withChain_refines {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : Bits) :
    let prior := AddressedRowClosurePairedWires.run mode T D tape
    let next := withChain mode T D tape
    next.1.map Result.observe = prior.1.map Result.observe ∧
      next.2 ≤ prior.2+AddressedUniformChain.budget (6*(4*n^2)) :=
  PaidVertexRounding.runnerUsingMeasuredPreparation_builder_refines prepare residual
    AddressedRowClosurePairedWires.prepare_refines AddressedUniformChain.materialize
    BinaryUniformChainControl.materializeClosed (fun B => AddressedUniformChain.budget B)
    AddressedUniformChain.materialize_value BinaryUniformChainControl.materializeClosed_value
    AddressedUniformChain.materialize_paid (fun _ _ => AddressedUniformChain.budget_mono)
    runBinary mode T D tape (residualSize D)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem run_refines {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := AddressedRowClosurePairedWires.run mode T D tape
    let next := run mode T D tape
    next.1.map Result.observe = prior.1.map Result.observe ∧ next.2 ≤ prior.2+addedWork n := by
  let prior := AddressedRowClosurePairedWires.run mode T D tape
  let chain := withChain mode T D tape
  let weighted := withWeightedPullbacks mode T D tape
  let next := run mode T D tape
  have first := withChain_refines mode T D tape
  have middle := PaidVertexRounding.runnerUsingAddressedWeightedPullbacks_refines prepare preparationDimensions
    residual (fun input => residualSize input) AddressedUniformChain.materialize runBinary mode T D tape
  have last := PaidVertexRounding.runnerUsingAddressedFinalPullbacks_refines prepare preparationDimensions
    residual (fun input => residualSize input) AddressedUniformChain.materialize AddressedUniformChain.materialize_value
    runBinary mode T D tape
  change chain.1.map Result.observe = prior.1.map Result.observe ∧
    chain.2 ≤ prior.2+AddressedUniformChain.budget (6*(4*n^2)) at first
  change weighted.1 = chain.1 ∧ weighted.2 ≤ chain.2+AddressedProjectionPullbacks.weightedBudget n at middle
  change next.1 = weighted.1 ∧ next.2 ≤ weighted.2+AddressedFinalPullbacks.finalBudget n at last
  change next.1.map Result.observe = prior.1.map Result.observe ∧ next.2 ≤ prior.2+addedWork n
  refine ⟨(congrArg (Option.map Result.observe) (last.1.trans middle.1)).trans first.1,?_⟩
  have firstWork := first.2
  have middleWork := middle.2
  have lastWork := last.2
  unfold addedWork
  omega

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  exact (run_refines mode T D tape).1.trans (AddressedRowClosurePairedWires.run_observe mode T D tape)

theorem run_accounted : Runner.Accounted run := by
  intro n mode T D tape out reached
  exact PaidVertexRounding.runnerUsingAddressedFinalPullbacks_result_paid prepare residual
    AddressedUniformChain.materialize (fun B => AddressedUniformChain.budget B)
    AddressedUniformChain.materialize_value AddressedUniformChain.materialize_paid runBinary
    (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)
    mode T D tape out reached

theorem run_polynomial : Runner.PolynomialWork run := by
  obtain ⟨base,paid⟩ := AddressedRowClosurePairedWires.run_polynomial
  refine ⟨base+addedWork X,?_⟩
  intro n b T y dimension trials width mode D fits tape
  change (run mode T D tape).2 ≤ _
  simp only [eval_add,addedWork_eval,eval_X]
  exact (run_refines mode T D tape).2.trans
    (Nat.add_le_add (paid dimension trials width mode D fits tape) (addedWork_mono dimension))

end DirectedFlowCutGap.AddressedShortcutProjectionRounding
