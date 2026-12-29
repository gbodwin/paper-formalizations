import Freeze.Short
noncomputable section
namespace PolynomialVFT.Freeze
open SimpleGraph Finset VFTSpanners
variable {V : Type} [DecidableEq V] {w : Sym2 V → ℝ} {E : Labels V}
  {x y : V} {k : ℕ} {W : ℝ}

omit [DecidableEq V] in
theorem divide (hW : ∀ e ∈ E, w e ≤ W) (p : (edgeGraph E).Walk x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : walkWeight w p + W ≤ a+b) :
    ∃ z, ∃ l : (edgeGraph E).Walk x z, ∃ r : (edgeGraph E).Walk z y,
      walkWeight w l ≤ a ∧ walkWeight w r ≤ b ∧
      walkWeight w l + walkWeight w r = walkWeight w p := by
  induction p generalizing a with
  | nil => exact ⟨_,.nil,.nil,by simpa using And.intro ha hb⟩
  | @cons u v z h p ih =>
    by_cases hh : walkWeight w (.cons h p) ≤ b
    · exact ⟨_,.nil,.cons h p,by simpa using ha,hh,by simp⟩
    have he := hW s(u,v) ((mem_edgeGraph _ _).mp ((mem_edgeSet _).mpr h)).1
    rw [walkWeight_cons] at ht hh
    obtain ⟨m,l,r,hl,hr,heq⟩ := ih (a:=a-w s(u,v)) (by linarith) (by linarith)
    exact ⟨m,.cons h l,r,by rw [walkWeight_cons];linarith,hr,
      by rw [walkWeight_cons,walkWeight_cons];linarith⟩

variable [Fintype V]

theorem minimum (hw : ∀ e, 0 ≤ w e) (p : (edgeGraph E).Walk x y) :
    ∃ a, Exact w E x y a ∧ a ≤ walkWeight w p := by
  obtain ⟨q,_,hm⟩ := exists_minimum_walk _ w hw ∅ x y ⟨p,by simp [Avoids]⟩
  exact ⟨_,⟨⟨q,rfl⟩,fun r => hm r (by simp [Avoids])⟩,hm p (by simp [Avoids])⟩

/-- Exact threshold decisions reduce to one common intermediate vertex and
two distances in the permanent part of the table. -/
theorem middle (hw : ∀ e, 0 ≤ w e) (hk : 1 ≤ k) (hW : ∀ e ∈ E, w e ≤ w s(x,y)) :
    ¬ test w (2*k-1) E s(x,y) ↔
    ∃ z a b, Exact w E x z a ∧ Exact w E z y b ∧ a ≤ k*w s(x,y) ∧
      b ≤ k*w s(x,y) ∧ a+b ≤ ((2*k-1:ℕ):ℝ)*w s(x,y) := by
  constructor
  · intro h
    rw [test,miss_iff w hw,not_lt] at h
    obtain ⟨p,_,hp⟩ := (distance_le_iff_exists_walk _ w hw _ _ _ _
      (mul_nonneg (Nat.cast_nonneg _) (hw _))).mp h
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (hw s(x,y))
    have cast : ((2*k-1 : ℕ) : ℝ) = 2*k-1 := by rw [Nat.cast_sub (by omega)];norm_num
    obtain ⟨z,l,r,hl,hr,heq⟩ := divide hW p hn hn (by rw [cast] at hp;linarith)
    obtain ⟨a,ha,hal⟩ := minimum hw l
    obtain ⟨b,hb,hbr⟩ := minimum hw r
    exact ⟨z,a,b,ha,hb,hal.trans hl,hbr.trans hr,by linarith⟩
  rintro ⟨z,a,b,⟨⟨p,hp⟩,_⟩,⟨⟨q,hq⟩,_⟩,_,_,hab⟩ h
  apply h
  exact ⟨x,y,rfl,p.append q,fun _ _ => mem_univ _,by rw [walkWeight_append,hp,hq];exact hab⟩

end PolynomialVFT.Freeze
