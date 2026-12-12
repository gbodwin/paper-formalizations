import DirectedFlowCutGap.FusedFamilyAddressed

/-! Return the chosen payload and the exact suffix from the addressed
machine. This interface has no precomputed count, index or trial bound. -/
namespace DirectedFlowCutGap.FusedFamilyDraw
open BinaryArithmetic
open StoredCountExecution (cells)
open FusedFamilyRejection (result)
open FusedFamilyMachine (input ready preparation)
open FusedFamilySemantics (expected project)
open FusedFamilyAddressed (dispatch limit)

def draw (xs : List Bits) (tape : Bits) : Option (Bits × Bits) × ℕ :=
  let packed := input xs tape
  let out := dispatch packed.1
  (out.1,packed.2+out.2+8)

def cost (N : ℕ) := preparation N+limit N+8

attribute [local irreducible] input dispatch limit in
theorem draw_spec (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs tape).1 = (MeasuredDefaultFamilySampler.draw xs positive tape).1.map project ∧
    (draw xs tape).2 ≤ cost (cells xs) := by
  have within := List.getElem?_eq_getElem (l:=xs) (FusedFamilyTrace.in_range positive tape)
  obtain ⟨same,paid⟩ := FusedFamilyAddressed.dispatch_spec within
  have charge := (ready xs tape).2.2.1
  rw [FusedFamilySemantics.draw_eq]
  exact ⟨same,Nat.add_le_add_right (Nat.add_le_add charge paid) 8⟩

end DirectedFlowCutGap.FusedFamilyDraw
