import DirectedFlowCutGap.FusedFamilyDraw

/-! One polynomial in stored-list length and payload length covers the
entire sampler including failed attempts, address work and final readback. -/
namespace DirectedFlowCutGap.FusedFamilyPolynomial
open BinaryArithmetic Polynomial OriginalGraphCostEnvelope
open AddressedCachedController (stepWork)
open AddressedCachedRunBudget (work_mono)
open AddressedCachedTableRead (queryWork)
open StoredCountExecution (cells)
open FusedFamilyTrace (gas)
open FusedFamilyAddressed (limit)
open FusedFamilyDraw (draw draw_spec cost)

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

set_option maxHeartbeats 1100000 in
theorem cost_covered {ι : Type} {size N : ι → ℕ} (input : Covered size N) :
    Covered size (fun i => cost (N i)) := by
  let steps (i : ι) := gas (N i)
  have instruction : Covered size steps := by
    simp only [steps,gas,FusedFamilyTrace.limit,PhysicalBoundedDrawProgram.instructionBound,StoredFamilyTrace.budget]
    cover_arithmetic
  let initialRecords (i : ι) := AddressedPackedStateImport.loadedRecords (N i) (N i)
  let initialExtent (i : ι) := AddressedPackedStateImport.loadedExtent (N i)
  have startE : Covered size initialExtent := by
    simp only [initialExtent,AddressedPackedStateImport.loadedExtent]
    cover_arithmetic
  have startP : Covered size initialRecords := by
    simp only [initialRecords,AddressedPackedStateImport.loadedRecords,AddressedCachedController.stepCells]
    cover_arithmetic
  have loadWork := step_covered 4 startP startE (input.add (Covered.const 1)) (input.add input)
  let H (i : ι) := N i+1
  let F (i : ι) := AddressedCachedRunBudget.extentLimit (H i) (initialExtent i) (steps i)
  let P (i : ι) := AddressedCachedRunBudget.physicalLimit (H i) (N i) (initialRecords i) (initialExtent i) (steps i)
  let E (i : ι) := F i+3*(H i+steps i)+11
  have runExtent : Covered size F := by
    simp only [F,AddressedCachedRunBudget.extentLimit,H]
    cover_arithmetic
  have runPhysical : Covered size P := by
    simp only [P,AddressedCachedRunBudget.physicalLimit,AddressedCachedController.stepCells,H]
    cover_arithmetic
  have runWork := step_covered 169 runPhysical runExtent
    ((input.add (Covered.const 1)).add instruction) (input.add instruction)
  have terminalExtent : Covered size E := by
    simp only [E,H]
    cover_arithmetic
  have retained : Covered size (fun i => P i+2*(N i+1)*AddressedCachedTableRead.queryCells (E i) (N i+steps i)) := by
    simp only [AddressedCachedTableRead.queryCells]
    cover_arithmetic
  have readWork := query_covered retained terminalExtent (input.add instruction)
  simp only [cost,FusedFamilyMachine.preparation,limit,AddressedPackedStateImport.importBudget,
    AddressedCachedRunBudget.paidLimit,FusedFamilyAddressed.budget]
  cover_arithmetic

theorem polynomial : ∃ p : Polynomial ℕ, ∀ (xs : List Bits), 0 < xs.length → ∀ tape,
    (draw xs tape).2 ≤ p.eval (StoredFamilyPolynomial.size xs) := by
  have covered : Covered StoredFamilyPolynomial.size cells := by
    unfold cells
    cover_arithmetic
  obtain ⟨p,cap⟩ := cost_covered covered
  exact ⟨p,fun xs positive tape => (draw_spec xs positive tape).2.trans (cap xs)⟩

end DirectedFlowCutGap.FusedFamilyPolynomial
