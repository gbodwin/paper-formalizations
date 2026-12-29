import PathDiscrepancy.Rails
import PathDiscrepancy.LadderRows

/-! Appendix A. Straight-line drawings of both the ladder and the graph
whose vertices are its unoriented edges. -/
namespace PathDiscrepancy.Ladder
open Diagram Finset
def gx (u : V) := 2*u.1 + u.2.toNat
def gy (u : V) := u.2.toNat
def forward (u v : V) := grid u v ∧ gx u < gx v

theorem grid_layout : Layout forward gx gy := by
  constructor
  · rintro ⟨i,b⟩ ⟨j,d⟩
    cases b <;> cases d <;> simp [gx,gy]
  · rintro ⟨i,b⟩ ⟨j,d⟩
    cases b <;> cases d <;> simp [forward,grid,rail,diagonal,gx,gy] <;> omega
  · rintro ⟨i,b⟩ v _ _ ⟨j,d⟩
    cases b <;> cases d <;> simp [gx,gy] <;> omega
  · rintro ⟨i,b⟩ v ⟨j,d⟩ q _ _ _ _
    cases b <;> cases d <;> simp [gx] <;> omega

abbrev Slot := ℕ × Option Bool
def keyAt : Slot → Sym2 V
  | (i,none) => s((i,false),(i,true))
  | (i,some b) => s((i,b),(i+1,b))
def sx : Slot → ℕ
  | (i,none) => 2*i
  | (i,some _) => 2*i+1
def sy : Slot → ℕ
  | (_,none) => 1
  | (_,some b) => 2*b.toNat
def link (u v : Slot) := line (keyAt u) (keyAt v) ∧ sx u < sx v

theorem slot_inj (u v : Slot) (h : keyAt u = keyAt v) : u = v := by
  obtain ⟨i, _|b⟩ := u <;> obtain ⟨j, _|d⟩ := v <;>
    simp [keyAt] at h ⊢ <;> grind

theorem shape (u v : Slot) (e : link u v) : rail sx sy u v ∨ diagonal sx sy u v := by
  obtain ⟨⟨_,w,m,p⟩,lt⟩ := e
  obtain ⟨i, _|b⟩ := u <;> obtain ⟨j, _|d⟩ := v <;>
    simp [rail,diagonal,keyAt,sx,sy,Sym2.mem_iff] at m p lt ⊢ <;>
    rcases m with rfl|rfl <;> simp at p <;> (try cases b) <;> (try cases d) <;> simp_all <;> omega

theorem line_layout : Layout link sx sy := by
  refine ⟨?_,shape,?_,?_⟩
  · rintro ⟨i, _|b⟩ ⟨j, _|d⟩ <;> simp [sx,sy] <;> (try cases b) <;> (try cases d) <;> simp_all
  · rintro ⟨i, _|b⟩ v _ _ ⟨j, _|d⟩ <;> simp [sx,sy] <;> omega
  · rintro ⟨i, _|b⟩ ⟨j, _|d⟩ ⟨k, _|f⟩ ⟨l, _|m⟩ _ _ a c e <;>
      simp [diagonal,sx] at a c e ⊢ <;> omega

end PathDiscrepancy.Ladder
