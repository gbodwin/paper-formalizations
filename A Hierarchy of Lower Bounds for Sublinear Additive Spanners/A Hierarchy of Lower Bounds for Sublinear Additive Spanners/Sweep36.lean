import Two36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {K R n N E J C I p i q : ℕ} {A : Set V}

def Flex (G S : Graph V) (A : Set V) (n E J : ℕ) :=
  ∀ x y m, Walk G.adj x y m → m ≤ n → Near S x y (m+E) ∨
    (Access S A (m+J) x ∧ Access S A (m+J) y)

theorem empty : Flex G S A 0 0 J := by
  intro x y m w h
  have : m = 0 := by omega
  subst m
  obtain ⟨_,rfl,rfl,_⟩ := line w
  exact Or.inl (Near.refl _ _)

theorem Flex.localize (f : Flex G S A n E J) :
    Local G S A n E (n+J) := by
  intro x y m w h
  rcases f _ _ _ w h with z|⟨a,b⟩
  · exact Or.inl z
  exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩

theorem Flex.relax {B : ℕ} (f : Flex G S A n E J) (h : E ≤ B) : Flex G S A n B J := by
  intro x y m w g
  exact (f _ _ _ w g).imp_left fun r => r.weaken (by omega)

/-- Extend from either end. Only the requested length needs to fit the cutoff. -/
theorem Free.sweep (T : Free G S K R) (hi : 2 ≤ i) (hk : i ≤ K)
    (f : Flex G S (T.centers (i+1)) n E J)
    (l : Local G S (T.centers i) p C I) (j : 3*I ≤ J)
    (b : N ≤ n+q*p) (u : N+2*I ≤ (R+4)^i) :
    Flex G S (T.centers (i+1)) N (max E (4*I)+q*C) J := by
  intro x y m w h
  have a := h.trans b
  clear b
  induction q generalizing x y m with
  | zero =>
    exact (f _ _ _ w (by simp at a;omega)).imp_left fun r => r.weaken (by omega)
  | succ q ih =>
    rw [Nat.succ_mul q] at a ⊢
    by_cases sm : m ≤ n
    · exact (f _ _ _ w sm).imp_left fun r => r.weaken (by omega)
    let B := max E (4*I)+(q*C+C)
    have test (x y : V) (v : Walk G.adj x y m) :
        Near S x y (m+B) ∨
        (Access S (T.centers (i+1)) (m+J) x ∧ Access S (T.centers (i+1)) (m+J) y) ∨
        Access S (T.centers i) I x := by
      obtain ⟨z,t,r⟩ := divide v (min p m) (by omega)
      rcases l _ _ _ t (by omega) with s|⟨g,_⟩
      · rcases ih _ _ _ r (by omega) (by omega) with d|⟨⟨a,g,d⟩,e⟩
        · exact Or.inl ((s.trans d).weaken (by unfold B; omega))
        have path := (show Near G x z (min p m) from ⟨_,t,le_rfl⟩).trans (d.lift T.sub)
        have ac := T.forest (i+1) (by omega) (by omega) x a _ g path
        exact Or.inr (Or.inl ⟨ac.more (by omega),e.more (by omega)⟩)
      exact Or.inr (Or.inr g)
    rcases test x y w with d|g|a
    · exact Or.inl d
    · exact Or.inr g
    rcases test y x (w.rev.mono fun _ _ e => G.symm e) with d|g|b
    · exact Or.inl d.flip
    · exact Or.inr g.symm
    have cross : Broken G S (T.centers i) m 0 I 1 x y :=
      ⟨x,y,0,0,m,0,0,by omega,by decide,.refl _ _,⟨_,w,le_rfl⟩,.refl _ _,
        Near.refl _ _,Near.refl _ _,a,b⟩
    have cut : m+2*I ≤ (R+2*1+2)^i := by
      rw [show R+2*1+2=R+4 by omega]
      omega
    rcases resolve T.sub (T.forest _ (by omega) (by omega)) (T.bridge i (by omega) hk)
      cross cut with d|⟨a,b⟩
    · exact Or.inl (d.weaken (by simp [extra,show i ≠ 1 by omega];omega))
    simp only [margin,show i ≠ 1 by omega,↓reduceIte] at a b
    exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩
end Uniform36
