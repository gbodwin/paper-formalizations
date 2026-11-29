import DirectedFlowCutGap.AddressedPackedRounding
import DirectedFlowCutGap.AddressedSourcePolynomial

/-! Compose the addressed work and space envelopes with the original
hard-round preparation and termination bounds. -/
namespace DirectedFlowCutGap.AddressedPackedResources

open BinaryArithmetic Polynomial OriginalGraphCostEnvelope
open AddressedCachedController (stepWork)
open AddressedCachedRunBudget (work_mono)
open AddressedCachedTableRead (queryWork)
open PhysicalIntegerRounding (boundaryWords)
open RetainedGridState (PairFlags)
open RawGraphControllerProgram (instructionBound)
open PhysicalIntegerRoundingCost (boundaryBudget)
open AddressedPackedRounding (budget hard)

private theorem boundary_paid (n L T : ℕ) : (boundaryWords n L T).paid ≤ boundaryBudget n L T := by
  have cap (x : ℕ) : (BinaryNaturalView.encode x).2 ≤ 16*(x+1)^2 :=
    (BinaryNaturalView.encode_paid x).trans (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) 1) 2))
  have hn := cap n
  have hl := cap L
  have ht := cap T
  unfold boundaryWords boundaryBudget
  dsimp only
  omega

def hardBudget (n L T : ℕ) : ℕ :=
  let cells := preparedCells n L T
  let steps := instructionBound n L (cells+1) T.bits
  boundaryBudget n L T+(64*cells^3+16)+budget n (cells+1) cells cells steps+8

set_option maxHeartbeats 1000000 in
theorem hard_paid {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits) :
    (hard T adj L positive tape).2 ≤ hardBudget n L T := by
  let words := boundaryWords n L T
  let graph := GraphRelaxationRefinement.matrix adj
  let packed := RawGraphInputStore.prepare graph words.dimension words.level words.trials tape
  let cells := preparedCells n L T
  have size : packed.1.heap.length = cells := by
    change (RawGraphInputStore.prepare graph words.dimension words.level words.trials tape).1.heap.length = _
    rw [RawGraphInputStore.exact_cells]
    simpa only [graph,words,PhysicalIntegerRounding.boundary_dimension,PhysicalIntegerRounding.boundary_level,
      PhysicalIntegerRounding.boundary_trials] using preparedCells_eq adj L T
  have inputFee : packed.2 ≤ 64*cells^3+16 := by
    have charge := (RawGraphInputStore.prepare_spec (L:=L) adj T.bits tape).2
    rw [show RawGraphInputStore.cells graph n.bits L.bits T.bits = cells from preparedCells_eq adj L T] at charge
    simpa only [packed,graph,words,PhysicalIntegerRounding.boundary_dimension,PhysicalIntegerRounding.boundary_level,
      PhysicalIntegerRounding.boundary_trials] using charge
  have core := (AddressedPackedRounding.prepared_spec packed.1
    (GuardedFuelFreeRounding.packed_input adj L T tape) positive).2
  rw [size] at core
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (boundary_paid n L T) inputFee) core) 8

private theorem steps_le_base (n L T : ℕ) :
    instructionBound n L (preparedCells n L T+1) T.bits ≤ packedCost n L T := by
  let t := instructionBound n L (preparedCells n L T+1) T.bits
  let guard := GuardedReferenceExecution.guardCost 26704
  have positive : 1 ≤ guard := by decide
  have lower : t ≤ (t+1)*guard := by
    calc
      t ≤ t+1 := Nat.le_succ t
      _ = (t+1)*1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ positive
  exact lower.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

private theorem step_covered {ι : Type} {size P E H B : ι → ℕ} (code : ℕ)
    (phys : Covered size P) (extent : Covered size E) (logical : Covered size H) (width : Covered size B) :
    Covered size (fun x => stepWork code (P x) (E x) (H x) (B x)) := by
  obtain ⟨p,hp⟩ := phys
  obtain ⟨e,he⟩ := extent
  obtain ⟨h,hh⟩ := logical
  obtain ⟨b,hb⟩ := width
  obtain ⟨work,form⟩ := AddressedSourcePolynomial.step_work_polynomial code p e h b
  exact ⟨work,fun x => (work_mono (C:=code) (hp x) (he x) (hh x) (hb x)).trans_eq (form (size x)).symm⟩

private theorem query_covered {ι : Type} {size P E B : ι → ℕ}
    (phys : Covered size P) (extent : Covered size E) (width : Covered size B) :
    Covered size (fun x => queryWork (P x) (E x) (B x)) := by
  obtain ⟨p,hp⟩ := phys
  obtain ⟨e,he⟩ := extent
  obtain ⟨b,hb⟩ := width
  obtain ⟨work,form⟩ := AddressedSourcePolynomial.query_work_polynomial p e b
  exact ⟨work,fun x => (Nat.add_le_add_right
    (AddressedCachedWorkBound.readInstructionBudget_mono (C:=0) (hp x) (he x) (hb x)) 16).trans_eq (form (size x)).symm⟩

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
  obtain ⟨solver,solveBound⟩ := bounded_trials_polynomial
  have instruction : Covered size steps :=
    ⟨solver,fun d => (steps_le_base d.vertices d.level d.trials).trans
      (solveBound d.vertices d.level d.trials d.level_le)⟩
  let initialRecords (d : Parameters) := AddressedPackedStateImport.loadedRecords (cells d) (cells d)
  let initialExtent (d : Parameters) := AddressedPackedStateImport.loadedExtent (cells d)
  have startE : Covered size initialExtent := by
    simp only [initialExtent,AddressedPackedStateImport.loadedExtent]
    cover_arithmetic
  have startP : Covered size initialRecords := by
    simp only [initialRecords,AddressedPackedStateImport.loadedRecords,AddressedCachedController.stepCells]
    cover_arithmetic
  have loadWork := step_covered 4 startP startE (inputCells.add (Covered.const 1)) (inputCells.add inputCells)
  let H (d : Parameters) := cells d+1
  let F (d : Parameters) := AddressedCachedRunBudget.extentLimit (H d) (initialExtent d) (steps d)
  let P (d : Parameters) := AddressedCachedRunBudget.physicalLimit (H d) (cells d) (initialRecords d) (initialExtent d) (steps d)
  let E (d : Parameters) := AddressedPackedDispatch.extentAfter (H d) (initialExtent d) (steps d)
  have runExtent : Covered size F := by
    simp only [F,AddressedCachedRunBudget.extentLimit,H]
    cover_arithmetic
  have runPhysical : Covered size P := by
    simp only [P,AddressedCachedRunBudget.physicalLimit,AddressedCachedController.stepCells,H]
    cover_arithmetic
  have runWork := step_covered 26704 runPhysical runExtent
    ((inputCells.add (Covered.const 1)).add instruction) (inputCells.add instruction)
  have terminalExtent : Covered size E := by
    simp only [E,AddressedPackedDispatch.extentAfter,H]
    cover_arithmetic
  have retained : Covered size (fun d => P d+2*(n d+1)*AddressedCachedTableRead.queryCells (E d) (cells d+steps d)) := by
    simp only [AddressedCachedTableRead.queryCells]
    cover_arithmetic
  have readWork := query_covered retained terminalExtent (inputCells.add instruction)
  change Covered size (fun d => boundaryBudget (n d) (L d) (T d)+(64*cells d^3+16)+
    (AddressedPackedStateImport.importBudget (cells d) (cells d)+
      (AddressedCachedRunBudget.paidLimit 26704 (H d) (cells d) (initialRecords d) (initialExtent d) (steps d)+
        8*(steps d+1)+8)+AddressedPackedMask.budget (n d) (P d) (E d) (cells d+steps d)+8)+8)
  simp only [boundaryBudget,AddressedPackedStateImport.importBudget,AddressedCachedRunBudget.paidLimit,AddressedPackedMask.budget,H]
  cover_arithmetic

theorem hard_budget_polynomial : ∃ p : Polynomial ℕ, ∀ n L T, L≤n → hardBudget n L T ≤ p.eval (n+T) := by
  obtain ⟨p,cap⟩ := total_covered
  exact ⟨p,fun n L T inside => cap ⟨n,L,T,inside⟩⟩

theorem hard_polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ)
    (positive : 0<L) (_inside : L≤n) (tape : Bits), (hard T adj L positive tape).2 ≤ p.eval (n+T) := by
  obtain ⟨p,cap⟩ := hard_budget_polynomial
  exact ⟨p,fun {n} T adj L positive inside tape =>
    (hard_paid T adj L positive tape).trans (cap n L T inside)⟩

end DirectedFlowCutGap.AddressedPackedResources
