import DirectedFlowCutGap.CachedSnapshots
import DirectedFlowCutGap.PhysicalSourceReadback

/-! Original fractional input, cached dispatch trace and terminal plan.
This measures the full sequence of logical states, independent of how
many of those states an implementation elects to keep. -/
namespace DirectedFlowCutGap.PlanSnapshots
open BinaryArithmetic (Bits)
open BinaryFractionalGuesses (Input)
open PhysicalSourceDispatch (input initial program instructionPolynomial)
open CachedReferenceExecution (FastState)
open CachedSnapshots (collect footprint)
open PhysicalSourceReadback (runWithBitCharges)
open Polynomial

attribute [local irreducible] program instructionPolynomial

def trace (source : Bits) :=
  collect program (BinarySourceFuel.compute source.length).1 (FastState.ofReference (initial source))

noncomputable def poly : Polynomial ℕ :=
  MachineSnapshots.budget 13384 1 0 (instructionPolynomial+1)

private theorem evaluated (l : ℕ) :
    poly.eval l = MachineSnapshots.budget 13384 1 0 (BinarySourceFuel.compute l).1 := by
  rw [BinarySourceFuel.fuel_value]
  simp only [poly,MachineSnapshots.budget,MachineSnapshots.allowance,eval_add,eval_mul,
    eval_one,eval_zero,eval_ofNat]

theorem storage (source : Bits) :
    ((trace source).map footprint).sum ≤ poly.eval source.length := by
  rw [evaluated]
  apply CachedSnapshots.storage
  simp [CachedReferenceExecution.freeze_ofReference,initial,ImmutableReferenceSimulation.State.Bounded,
    ImmutableReferenceSimulation.State.records,ImmutableReferenceSimulation.Registers.All,
    ImmutableReferenceSimulation.Heap.Bounded]

def observe (n : ℕ) (source : Bits) : Option (PhysicalCoverReader.Plan n) := do
  let last ← (trace source).getLast?
  (BinaryCoverReadback.readPlanWithBitCharge n last.store last.registers.d).1

private theorem from_success (src : Bits) (output : FastState 13384 × ℕ)
    (h : PhysicalSourceBinaryCache.reference src = some output) :
    (trace src).getLast? = some output.1 ∧
    (trace src).length ≤ instructionPolynomial.eval src.length + 1 := by
  unfold PhysicalSourceBinaryCache.reference at h
  obtain ⟨last,len⟩ := CachedSnapshots.terminal h
  exact ⟨last,len.trans (BinarySourceFuel.fuel_value src.length).le⟩

theorem terminal {n : ℕ} (D : Input n) :
    let src := (BinarySourceSerialization.run D).1
    let answer := PhysicalSourceBinaryCache.evaluate D src (BinarySourceSerialization.run_value D)
    (trace src).getLast? = some answer.1.1 ∧
    (trace src).length ≤ instructionPolynomial.eval src.length + 1 := by
  let src := (BinarySourceSerialization.run D).1
  have done := (PhysicalSourceBinaryCache.value_eq D src (BinarySourceSerialization.run_value D)).symm
  exact from_success src _ done

theorem exact_plan {n : ℕ} (D : Input n) :
    observe n (BinarySourceSerialization.run D).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  unfold observe
  rw [(terminal D).1]
  change (runWithBitCharges D).1.1 = _
  obtain ⟨_,_,ran,_,_⟩ := PhysicalSourceReadback.run_eq D
  rw [PhysicalSourceReadback.metered_plan,ran]
  rfl

theorem polynomial : ∃ q : Polynomial ℕ, ∀ {n : ℕ} (D : Input n),
    let src := (BinarySourceSerialization.run D).1
    ((trace src).map footprint).sum + ((runWithBitCharges D).1.2+(runWithBitCharges D).2) ≤
      q.eval src.length := by
  obtain ⟨p,paid⟩ := PhysicalSourceReadback.bitCharges_polynomial
  refine ⟨poly+p,fun {n} D => ?_⟩
  dsimp only
  rw [eval_add,BinarySourceSerialization.run_value]
  exact Nat.add_le_add (storage (input D)) (paid D)

end DirectedFlowCutGap.PlanSnapshots
