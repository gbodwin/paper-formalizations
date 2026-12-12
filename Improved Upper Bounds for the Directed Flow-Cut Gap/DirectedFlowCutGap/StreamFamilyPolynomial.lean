import DirectedFlowCutGap.StreamFamilyDraw

/-! One polynomial in stored-list length and payload length covers the
entire sampler including failed attempts, address work and direct output. -/
namespace DirectedFlowCutGap.StreamFamilyPolynomial
open BinaryArithmetic Polynomial OriginalGraphCostEnvelope
open AddressedCachedController (stepWork)
open AddressedCachedRunBudget (work_mono)
open StreamFamilyTrace (gas)
open StreamFamilyAddressed (limit)
open StreamFamilyDraw (draw draw_spec cost)

private theorem step_covered {ι : Type} {size P E H B : ι → ℕ} (code : ℕ)
    (phys : Covered size P) (extent : Covered size E) (logical : Covered size H) (width : Covered size B) :
    Covered size (fun x => stepWork code (P x) (E x) (H x) (B x)) := by
  obtain ⟨p,hp⟩ := phys
  obtain ⟨e,he⟩ := extent
  obtain ⟨h,hh⟩ := logical
  obtain ⟨b,hb⟩ := width
  obtain ⟨work,form⟩ := AddressedSourcePolynomial.step_work_polynomial code p e h b
  exact ⟨work,fun x => (work_mono (C:=code) (hp x) (he x) (hh x) (hb x)).trans_eq (form (size x)).symm⟩

open AddressedPackedStateImport (loadedRecords loadedExtent importBudget)
open StoredFamilyPolynomial (size)

set_option maxHeartbeats 750000 in
theorem cost_covered : Covered size (fun xs => cost (size xs)) := by
  have input : Covered size size := Covered.id
  let steps (xs : List Bits) := gas (8*size xs+4)
  have instruction : Covered size steps := by
    simp only [steps,gas,EmittedFamilyMachine.gas,FusedFamilyTrace.gas,FusedFamilyTrace.limit,
      PhysicalBoundedDrawProgram.instructionBound,StoredFamilyTrace.budget]
    cover_arithmetic
  let F (xs : List Bits) := AddressedCachedRunBudget.extentLimit 1 (loadedExtent 0) (steps xs)
  let P (xs : List Bits) := AddressedCachedRunBudget.physicalLimit 1 0 (loadedRecords 0 0) (loadedExtent 0) (steps xs)
  have fixedE : Covered size (fun _ => loadedExtent 0) := Covered.const _
  have fixedP : Covered size (fun _ => loadedRecords 0 0) := Covered.const _
  have fixedLoad : Covered size (fun _ => importBudget 0 0) := Covered.const _
  have runExtent : Covered size F := by
    simp only [F,AddressedCachedRunBudget.extentLimit]
    cover_arithmetic
  have runPhysical : Covered size P := by
    simp only [P,AddressedCachedRunBudget.physicalLimit,AddressedCachedController.stepCells]
    cover_arithmetic
  have runWork := step_covered 208 runPhysical runExtent
    ((Covered.const 1).add instruction) ((Covered.const 0).add instruction)
  simp only [cost,limit,AddressedCachedRunBudget.paidLimit]
  cover_arithmetic

theorem polynomial : ∃ p : Polynomial ℕ, ∀ (xs : List Bits), 0 < xs.length → ∀ tape,
    (draw xs tape).2 ≤ p.eval (size xs) := by
  obtain ⟨p,cap⟩ := cost_covered
  exact ⟨p,fun xs positive tape => (draw_spec xs positive tape).2.trans (cap xs)⟩

end DirectedFlowCutGap.StreamFamilyPolynomial
