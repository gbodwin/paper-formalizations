import Weak.Grid
noncomputable section
namespace Directed.Grid
open Finset Adaptive
variable {L : ℕ} [NeZero L] {x y : Node L}

omit [NeZero L] in
theorem ends {S} (p : Can arc S x y) : x = y ∨ out x ∧ into y := by
  induction p with
  | refl => exact .inl rfl
  | edge e => exact .inr ⟨e.1,e.2.1⟩
  | step e _ _ ih => exact .inr ⟨e.1,ih.elim (fun h => h ▸ e.2.1) And.right⟩

theorem long (m : (x,y) ∈ pairs L) {S} (p : Can arc S x y) : L ≤ S.card := by
  have l : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h := (Adaptive.start (G:=arc) l).far ⟨(x,y),m⟩ S p
  simp only [w0,sum_const,nsmul_eq_mul,one_div,← div_eq_mul_inv,one_le_div l] at h
  exact_mod_cast h

theorem classify (m : (x,y) ∈ pairs L) {S} (p : Can arc S x y) :
    (x,y) = key L ∨ out x ∧ into y ∧ a x + da x = 0 ∧ a y = L ∧ b y = 0 := by
  have pos := NeZero.pos L
  rcases ends p with eq|⟨u,v⟩
  · subst y
    have := long m (.refl x : Can arc ∅ x x)
    simp at this; omega
  have dest : b y = 0 ∧ a y ≤ L ∨ a y = 0 ∧ b y ≤ L := by
    rcases y with _|⟨⟨i,j⟩⟩|w
    · exact False.elim v
    · by_cases h : j.val = 0 <;> simp [a,b,h,i.isLt.le,j.isLt.le]
    cases w <;> simp [a,b]
  cases dest with
  | inl f =>
    obtain ⟨_,_,h,c⟩ := alongA u v f.1 f.2
    have := long m c
    have z := f.2
    exact .inr ⟨u,v,by omega,by omega,f.1⟩
  | inr f =>
    obtain ⟨_,_,h,c⟩ := alongB u v f.1 f.2
    have := long m c
    have z := f.2
    have h1 : b y = L := by omega
    have h2 : b x + db x = 0 := by omega
    have aa : x = left none := by
      rcases x with i|⟨⟨i,j⟩⟩|w
      · cases i <;> simp [left,b,db] at h2 ⊢; omega
      · simp [b,db] at h2
      exact False.elim u
    subst x
    left
    rcases y with _|⟨⟨j,k⟩⟩|w
    · exact False.elim v
    · simp only [b] at h1; omega
    cases w <;> simp [b,key,right] at h1 ⊢; omega
end Directed.Grid
