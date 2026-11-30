import DirectedFlowCutGap.AddressedCompactPackedRounding
import DirectedFlowCutGap.AddressedPackedResources

/-! Bound actual compact hard rounding from the original graph and parameters,
including source preparation, packed import, guarded execution and mask readback. -/
namespace DirectedFlowCutGap.AddressedCompactPackedResources

open BinaryArithmetic Polynomial OriginalGraphCostEnvelope
open PhysicalIntegerRounding (boundaryWords)
open PhysicalIntegerRoundingCost (boundaryBudget)
open RetainedGridState (PairFlags)
open RawGraphControllerProgram (instructionBound)
open AddressedCompactPackedRounding (hard preparedBudget preparedBudget_eval startupCost)
open AddressedCompactPackedImport (startupRecords)
open AddressedPackedResources (boundary_paid steps_le_base)

private theorem preparedBudget_mono {startup records n H B cells steps n' H' B' cells' steps' : ℕ}
    (vertices : n ≤ n') (logical : H ≤ H') (width : B ≤ B') (input : cells ≤ cells') (time : steps ≤ steps') :
    preparedBudget startup records n H B cells steps ≤ preparedBudget startup records n' H' B' cells' steps' := by
  dsimp only [preparedBudget,AddressedCompactPackedImport.importBudget,AddressedCompactPackedMask.budget]
  gcongr

def hardBudget (n L T : ℕ) : ℕ :=
  let cells := preparedCells n L T
  let steps := instructionBound n L (cells+1) T.bits
  boundaryBudget n L T+(64*cells^3+16)+preparedBudget startupCost startupRecords n (cells+1) cells cells steps+8

set_option maxHeartbeats 1000000 in
theorem hard_paid {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits) :
    (hard T adj L positive tape).2 ≤ hardBudget n L T := by
  let words := boundaryWords n L T
  let graph := GraphRelaxationRefinement.matrix adj
  let packed := RawGraphInputStore.prepare graph words.dimension words.level words.trials tape
  let cells := preparedCells n L T
  have size : packed.1.heap.length=cells := by
    change (RawGraphInputStore.prepare graph words.dimension words.level words.trials tape).1.heap.length=_
    rw [RawGraphInputStore.exact_cells]
    simpa only [graph,words,PhysicalIntegerRounding.boundary_dimension,PhysicalIntegerRounding.boundary_level,
      PhysicalIntegerRounding.boundary_trials] using preparedCells_eq adj L T
  have packedFee : packed.2 ≤ 64*cells^3+16 := by
    have fee := (RawGraphInputStore.prepare_spec (L:=L) adj T.bits tape).2
    rw [show RawGraphInputStore.cells graph n.bits L.bits T.bits=cells from preparedCells_eq adj L T] at fee
    simpa only [packed,graph,words,PhysicalIntegerRounding.boundary_dimension,PhysicalIntegerRounding.boundary_level,
      PhysicalIntegerRounding.boundary_trials] using fee
  have core := (AddressedCompactPackedRounding.prepared_spec packed.1
    (GuardedFuelFreeRounding.packed_input adj L T tape) positive).2
  rw [size] at core
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (boundary_paid n L T) packedFee) core) 8

private structure Parameters where
  vertices : ℕ
  level : ℕ
  trials : ℕ
  level_le : level ≤ vertices

private def size (d : Parameters) : ℕ := d.vertices+d.trials

private def cells (d : Parameters) : ℕ := preparedCells d.vertices d.level d.trials

private def steps (d : Parameters) : ℕ := instructionBound d.vertices d.level (cells d+1) d.trials.bits

set_option maxHeartbeats 1000000 in
private theorem total_covered : Covered size (fun d => hardBudget d.vertices d.level d.trials) := by
  let n := Parameters.vertices
  let L := Parameters.level
  let T := Parameters.trials
  have vertices : Covered size n := Covered.id.of_le (fun _ => Nat.le_add_right _ _)
  have level : Covered size L := vertices.of_le Parameters.level_le
  have trials : Covered size T := Covered.id.of_le (fun _ => Nat.le_add_left _ _)
  have inputCells : Covered size cells := by
    change Covered size (fun d => 11+2*(n d+n d*n d+(n d).bits.length+(L d).bits.length+(T d).bits.length))
    simp only [Nat.size_eq_bits_len]
    cover_arithmetic
  obtain ⟨instruction,instructionBounded⟩ := bounded_trials_polynomial
  obtain ⟨stored,storedBounds⟩ := inputCells
  have inputCells : Covered size cells := ⟨stored,storedBounds⟩
  have core : Covered size
      (fun d => preparedBudget startupCost startupRecords (n d) (cells d+1) (cells d) (cells d) (steps d)) := by
    refine ⟨preparedBudget (C startupCost) (C startupRecords) X (stored+1) stored stored instruction,fun d => ?_⟩
    simp only [preparedBudget_eval,eval_C,eval_X,eval_add,eval_one]
    have input := storedBounds d
    have enough : steps d ≤ instruction.eval (size d) :=
      (steps_le_base d.vertices d.level d.trials).trans (instructionBounded d.vertices d.level d.trials d.level_le)
    exact preparedBudget_mono (Nat.le_add_right _ _) (Nat.add_le_add_right input 1) input input enough
  change Covered size (fun d => boundaryBudget (n d) (L d) (T d)+(64*cells d^3+16)+
    preparedBudget startupCost startupRecords (n d) (cells d+1) (cells d) (cells d) (steps d)+8)
  simp only [boundaryBudget]
  cover_arithmetic

theorem hard_budget_polynomial : ∃ p : Polynomial ℕ, ∀ n L T, L ≤ n → hardBudget n L T ≤ p.eval (n+T) := by
  obtain ⟨p,covered⟩ := total_covered
  exact ⟨p,fun n L T inside => covered ⟨n,L,T,inside⟩⟩

theorem hard_polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ)
    (positive : 0<L) (_inside : L ≤ n) (tape : Bits), (hard T adj L positive tape).2 ≤ p.eval (n+T) := by
  obtain ⟨p,cap⟩ := hard_budget_polynomial
  exact ⟨p,fun {n} T adj L positive inside tape =>
    (hard_paid T adj L positive tape).trans (cap n L T inside)⟩

end DirectedFlowCutGap.AddressedCompactPackedResources
