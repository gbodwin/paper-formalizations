import Hierarchy.FullScale
set_option autoImplicit false
namespace Hierarchy.Upper
open FullBlock
variable {V : Type} {G S : Graph V} {x y : V} {K R i n : ℕ}

/-- Keep a full interval at the target slope and control the cost of
access to the next level, without increasing any construction cutoff. -/
theorem Layers.fullLocal (T : Layers G S K R 1 2) (hr : 4 ≤ R)
    (hi : 2 ≤ i) (hK : i ≤ K) :
    ∃ C I, Local G S (T.centers (i+1)) (width R i) C I ∧
      R*C + saving R i ≤ 4*i*width R i ∧ R*I ≤ (R+4)*width R i := by
  induction i,hi using Nat.le_induction with
  | base =>
    simp only [width,saving,Nat.sub_self,pow_zero,mul_one]
    refine ⟨8*R+28+20,(R*(R+6)+2)+3*(R+7),?_,by nlinarith,by nlinarith⟩
    intro x y n w hn
    rcases T.longEnds hK w hn (initial hn) with h|⟨a,b⟩
    · exact Or.inl h
    · exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩
  | succ i hi ih =>
    obtain ⟨C,I,h,hc,ha⟩ := ih (by omega)
    rw [next hi,saving_next hi]
    refine ⟨_,_,?_,advance_cost (cover hr i) hi hc ha,advance_access ha⟩
    intro x y n w hn
    rcases intervals h (R+3) w hn with d|p
    · exact Or.inl (d.weaken (Nat.add_le_add_left (le_max_left _ _) _))
    have cut := (Nat.add_le_add_right hn (2*I)).trans (within hr hi ha)
    have cut' : n+2*I ≤ (R+2*1+2)^(i+1) := by simpa using cut
    rcases resolve T.sub (T.forest (i+2) (by omega) (by omega))
        (T.bridge (i+1) (by omega) hK) p cut' with d|⟨l,r⟩
    · have e : extra 1 (i+1) = 0 := by simp [extra,show i ≠ 0 by omega]
      rw [e,add_zero,show R+3-1=R+2 by omega] at d
      exact Or.inl (d.weaken (Nat.add_le_add_left (le_max_right _ _) _))
    · have e : margin 2 (i+1) = 0 := by simp [margin,show i ≠ 0 by omega]
      exact Or.inr ⟨l.more (by rw [e];omega),r.more (by rw [e];omega)⟩

theorem Layers.fullRoute (T : Layers G S K R 1 2) (hr : 4 ≤ R) (hk : 2 ≤ K)
    (w : Walk G.adj x y n) (h : n ≤ width R K) :
    ∃ e, Near S x y (n+e) ∧ R*e + saving R K ≤ 4*K*width R K := by
  obtain ⟨C,I,l,c,_⟩ := T.fullLocal hr hk le_rfl
  rcases l _ _ _ w h with q|⟨⟨a,u,_⟩,_⟩
  · exact ⟨C,q,c⟩
  rw [T.top] at u
  contradiction

theorem Layers.fullSlope (T : Layers G S K R 1 2) (hr : 4 ≤ R) (hk : 2 ≤ K) :
    Affine G S (R*width R K) (4*K*width R K - saving R K)
      (4*K*width R K*width R K) := by
  apply concat (positive hr K)
  · intro x y w
    obtain ⟨e,q,c⟩ := T.fullRoute hr hk w le_rfl
    refine ⟨e,q,?_⟩
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  intro x y n w h
  obtain ⟨e,q,c⟩ := T.fullRoute hr hk w h
  refine ⟨e,q,?_⟩
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (show R*e ≤ 4*K*width R K by omega)).trans
    (Nat.le_add_left _ _)
end Hierarchy.Upper
