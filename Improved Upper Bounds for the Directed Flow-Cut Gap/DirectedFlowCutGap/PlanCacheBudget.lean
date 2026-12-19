import DirectedFlowCutGap.PlanSnapshots
import DirectedFlowCutGap.CacheCounterSpace

/-! Even retaining every boundary state, including both counter arrays,
costs polynomial aggregate logical space in the serialized source length.
The existing binary metering covers the execution and readback charges. -/
namespace DirectedFlowCutGap.PlanCacheBudget
open BinaryFractionalGuesses (Input)
open BinaryArithmetic (Bits)
open PhysicalSourceDispatch (input initial instructionPolynomial)
open PhysicalSourceReadback (runWithBitCharges)
open PlanSnapshots (trace observe)
open CacheCounterSpace (space bound)
open Polynomial

attribute [local irreducible] instructionPolynomial PhysicalSourceDispatch.program

noncomputable def poly : Polynomial ℕ := bound 13384 1 0 (instructionPolynomial+1)

private theorem evaluated (n : ℕ) :
    poly.eval n = bound 13384 1 0 (BinarySourceFuel.compute n).1 := by
  rw [BinarySourceFuel.fuel_value]
  simp only [poly,bound,CacheCounterSpace.limit,CacheCounterSpace.cap,
    MachineSnapshots.allowance,eval_add,eval_mul,eval_one,eval_zero,eval_ofNat]

theorem storage (s : Bits) : ((trace s).map space).sum ≤ poly.eval s.length := by
  rw [evaluated]
  apply CacheCounterSpace.sequence
  simp [CachedReferenceExecution.freeze_ofReference,initial,ImmutableReferenceSimulation.State.Bounded,
    ImmutableReferenceSimulation.State.records,ImmutableReferenceSimulation.Registers.All,
    ImmutableReferenceSimulation.Heap.Bounded]

theorem plan : ∃ q : Polynomial ℕ, ∀ {n : ℕ} (D : Input n),
    let src := (BinarySourceSerialization.run D).1
    observe n src = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) ∧
    (trace src).length ≤ instructionPolynomial.eval src.length + 1 ∧
    ((trace src).map space).sum + ((runWithBitCharges D).1.2 + (runWithBitCharges D).2) ≤
      q.eval src.length := by
  obtain ⟨p,paid⟩ := PhysicalSourceReadback.bitCharges_polynomial
  refine ⟨poly+p,fun {n} D =>
    ⟨PlanSnapshots.exact_plan D,(PlanSnapshots.terminal D).2,?_⟩⟩
  rw [eval_add,BinarySourceSerialization.run_value]
  exact Nat.add_le_add (storage (input D)) (paid D)

end DirectedFlowCutGap.PlanCacheBudget
