import DirectedFlowCutGap.StoredFamilyQuery
import DirectedFlowCutGap.AddressedPackedResources

/-! A single polynomial bounds every stored query in the total encoding
length. The bound includes addressed import, guard and readback. -/
namespace DirectedFlowCutGap.StoredFamilyPolynomial
open BinaryArithmetic Polynomial OriginalGraphCostEnvelope
open AddressedCachedController (stepWork)
open AddressedCachedRunBudget (work_mono)
open AddressedCachedTableRead (queryWork)
open StoredFamilyQuery (query cost query_spec)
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

set_option maxHeartbeats 1150000 in
theorem cost_covered {ι : Type} {size N count width : ι → ℕ}
    (input : Covered size N) (number : Covered size count) (digits : Covered size width) :
    Covered size (fun i => cost (N i) (count i) (width i)) := by
  let steps (i : ι) := StoredFamilyTrace.budget (count i) (width i)
  have instruction : Covered size steps := by
    simp only [steps,StoredFamilyTrace.budget]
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
  have runWork := step_covered 64 runPhysical runExtent
    ((input.add (Covered.const 1)).add instruction) (input.add instruction)
  have terminalExtent : Covered size E := by
    simp only [E,H]
    cover_arithmetic
  have retained : Covered size (fun i => P i+2*(N i+1)*AddressedCachedTableRead.queryCells (E i) (N i+steps i)) := by
    simp only [AddressedCachedTableRead.queryCells]
    cover_arithmetic
  have readWork := query_covered retained terminalExtent (input.add instruction)
  simp only [cost,StoredFamilyQuery.limit,AddressedPackedStateImport.importBudget,StoredFamilyAddressed.limit,
    AddressedCachedRunBudget.paidLimit,StoredFamilyOutput.budget]
  cover_arithmetic

def size (xs : List Bits) : ℕ := xs.length+(xs.map List.length).sum

theorem polynomial : ∃ p : Polynomial ℕ, ∀ (xs : List Bits) (key source x : Bits),
    xs[value key]? = some x → (query xs key source).2 ≤ p.eval (size xs+key.length) := by
  let total (i : List Bits × Bits) := size i.1+i.2.length
  have n : Covered total (fun i => i.1.length) := Covered.id.of_le (by intro i; unfold total size; omega)
  have m : Covered total (fun i => (i.1.map List.length).sum) :=
    Covered.id.of_le (by intro i; unfold total size; omega)
  have k : Covered total (fun i => i.2.length) := Covered.id.of_le (fun _ => Nat.le_add_left _ _)
  have c : Covered total (fun i => StoredWordFamily.cells i.1 i.2) := by
    unfold StoredWordFamily.cells
    cover_arithmetic
  obtain ⟨p,bound⟩ := cost_covered c n k
  exact ⟨p,fun xs key source _ within => (query_spec source within).2.trans (bound (xs,key))⟩

end DirectedFlowCutGap.StoredFamilyPolynomial
