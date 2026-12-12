import DirectedFlowCutGap.EmittedFamilyAddressed

/-! One physical run returns the selected word followed by the exact
unused suffix. This includes success after bounded rejection. -/
namespace DirectedFlowCutGap.EmittedFamilyDraw
open BinaryArithmetic
open StoredCountExecution (cells)
open EmittedFamilyMachine (input ready preparation)
open EmittedFamilyAddressed (dispatch limit join)

def draw (xs : List Bits) (tape : Bits) : Option Bits × ℕ :=
  let packed := input xs tape
  let out := dispatch packed.1
  (out.1,packed.2+out.2+8)

def cost (N : ℕ) := preparation N+limit N+8

attribute [local irreducible] input dispatch limit in
theorem draw_spec (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs tape).1 = (FusedFamilyDraw.draw xs tape).1.map join ∧
    (draw xs tape).2 ≤ cost (cells xs) := by
  have within := List.getElem?_eq_getElem (l:=xs) (FusedFamilyTrace.in_range positive tape)
  obtain ⟨same,paid⟩ := EmittedFamilyAddressed.dispatch_spec within
  have charge := (ready xs tape).2.2.1
  rw [(FusedFamilyDraw.draw_spec xs positive tape).1,FusedFamilySemantics.draw_eq]
  exact ⟨same,Nat.add_le_add_right (Nat.add_le_add charge paid) 8⟩

end DirectedFlowCutGap.EmittedFamilyDraw
