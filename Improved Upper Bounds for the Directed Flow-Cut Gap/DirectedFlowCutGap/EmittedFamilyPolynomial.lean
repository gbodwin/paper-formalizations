import DirectedFlowCutGap.EmittedFamilyDraw

/-! One polynomial in stored-list length and payload length covers the
entire sampler including failed attempts, address work and direct output. -/
namespace DirectedFlowCutGap.EmittedFamilyPolynomial
open BinaryArithmetic Polynomial OriginalGraphCostEnvelope
open AddressedCachedController (stepWork)
open AddressedCachedRunBudget (work_mono)
open StoredCountExecution (cells)
open EmittedFamilyMachine (gas)
open EmittedFamilyAddressed (limit)
open EmittedFamilyDraw (draw draw_spec cost)

private theorem step_covered {ι : Type} {size P E H B : ι → ℕ} (code : ℕ)
    (phys : Covered size P) (extent : Covered size E) (logical : Covered size H) (width : Covered size B) :
    Covered size (fun x => stepWork code (P x) (E x) (H x) (B x)) := by
  obtain ⟨p,hp⟩ := phys
  obtain ⟨e,he⟩ := extent
  obtain ⟨h,hh⟩ := logical
  obtain ⟨b,hb⟩ := width
  obtain ⟨work,form⟩ := AddressedSourcePolynomial.step_work_polynomial code p e h b
  exact ⟨work,fun x => (work_mono (C:=code) (hp x) (he x) (hh x) (hb x)).trans_eq (form (size x)).symm⟩

set_option maxHeartbeats 1100000 in
theorem cost_covered {ι : Type} {size N : ι → ℕ} (input : Covered size N) :
    Covered size (fun i => cost (N i)) := by
  let steps (i : ι) := gas (N i)
  have instruction : Covered size steps := by
    simp only [steps,gas,FusedFamilyTrace.gas,FusedFamilyTrace.limit,PhysicalBoundedDrawProgram.instructionBound,StoredFamilyTrace.budget]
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
  have runExtent : Covered size F := by
    simp only [F,AddressedCachedRunBudget.extentLimit,H]
    cover_arithmetic
  have runPhysical : Covered size P := by
    simp only [P,AddressedCachedRunBudget.physicalLimit,AddressedCachedController.stepCells,H]
    cover_arithmetic
  have runWork := step_covered 174 runPhysical runExtent
    ((input.add (Covered.const 1)).add instruction) (input.add instruction)
  simp only [cost,EmittedFamilyMachine.preparation,limit,AddressedPackedStateImport.importBudget,
    AddressedCachedRunBudget.paidLimit]
  cover_arithmetic

theorem polynomial : ∃ p : Polynomial ℕ, ∀ (xs : List Bits), 0 < xs.length → ∀ tape,
    (draw xs tape).2 ≤ p.eval (StoredFamilyPolynomial.size xs) := by
  have covered : Covered StoredFamilyPolynomial.size cells := by
    unfold cells
    cover_arithmetic
  obtain ⟨p,cap⟩ := cost_covered covered
  exact ⟨p,fun xs positive tape => (draw_spec xs positive tape).2.trans (cap xs)⟩

end DirectedFlowCutGap.EmittedFamilyPolynomial
