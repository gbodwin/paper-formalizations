import DirectedFlowCutGap.StreamFamilyAddressed

/-! Attach a measured family prefix and use its own construction cost
as a conservative size parameter, without inspecting the random tape. -/
namespace DirectedFlowCutGap.StreamFamilyDraw
open BinaryArithmetic
open FamilyInputEncoding (write write_spec)
open StoredFamilyPolynomial (size)
open StreamFamilyAddressed (dispatch limit)

def applySource (run : ℕ → Bits → Option Bits × ℕ) (src : Bits × ℕ) : Option Bits × ℕ :=
  let out := run src.2 src.1
  (out.1,src.2+out.2+8)

def draw (xs : List Bits) (tape : Bits) := applySource dispatch (write tape xs)

theorem apply_spec {run : ℕ → Bits → Option Bits × ℕ} {src : Bits × ℕ} {b : Bits}
    {n q : ℕ} {out answer : Option Bits} (bytes : src.1 = b) (sizeEq : src.2 = n)
    (spec : (run n b).1 = out ∧ (run n b).2 ≤ q) (result : out = answer) :
    (applySource run src).1 = answer ∧ (applySource run src).2 ≤ n+q+8 := by
  simp only [applySource,bytes,sizeEq]
  exact ⟨spec.1.trans result,Nat.add_le_add_right (Nat.add_le_add_left spec.2 n) 8⟩

def cost (n : ℕ) := 8*n+4+limit (8*n+4)+8

attribute [local irreducible] dispatch limit write EmittedFamilyDraw.draw FusedFamilyDraw.draw in
theorem draw_spec (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs tape).1 = (EmittedFamilyDraw.draw xs tape).1 ∧
    (draw xs tape).2 ≤ cost (size xs) := by
  have within := List.getElem?_eq_getElem (l:=xs) (FusedFamilyTrace.in_range positive tape)
  have cap : (FamilyInputProgram.encode xs).length ≤ 8*size xs+4 := by
    rw [FamilyInputEncoding.length]
    omega
  obtain ⟨src,prep⟩ := write_spec tape xs
  have same := (EmittedFamilyDraw.draw_spec xs positive tape).1
  rw [(FusedFamilyDraw.draw_spec xs positive tape).1,FusedFamilySemantics.draw_eq] at same
  exact apply_spec (run:=dispatch) src prep (StreamFamilyAddressed.dispatch_spec within cap) same.symm

end DirectedFlowCutGap.StreamFamilyDraw
