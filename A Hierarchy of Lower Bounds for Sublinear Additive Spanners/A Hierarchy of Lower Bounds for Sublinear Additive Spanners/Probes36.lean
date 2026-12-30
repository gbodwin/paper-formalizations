import Improved36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {K R n b : ℕ} {x y : V}
structure Free (G S : Graph V) (K R : ℕ) extends Layers G S K R 1 2 where
  strict : ∀ L, Join G S (centers 1) (centers 2) L 2 0

namespace Free
variable (T : Free G S K R)
theorem probe (hk : 2 ≤ K) (t : ℕ) : Local G S (T.centers 2) t 6 (t+5) := by
  intro a c m p k
  rcases intervals T.base t p (by simpa using k) with q|q
  · exact Or.inl (q.weaken (by simp))
  rcases resolve T.sub (T.forest 2 (by decide) (by omega)) (T.strict (m+2))
    q (by omega) with d|⟨u,v⟩
  · exact Or.inl (d.weaken (by simp))
  exact Or.inr ⟨u.more (by omega),v.more (by omega)⟩

theorem quadratic (hk : 2 ≤ K)
    (w : Walk G.adj x y n) (hn : n ≤ R^2+2) (budget : Peel.fits (3*R) b n) :
    Near S x y (n+(b+23)) ∨
    (Access S (T.centers 3) (n+3*(3*R+5)) x ∧ Access S (T.centers 3) (n+3*(3*R+5)) y) := by
  induction b using Nat.strong_induction_on generalizing n x y with
  | h b ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      obtain ⟨_,rfl,rfl,_⟩ := line w
      exact Or.inl ((Near.refl _ _).weaken (by omega))
    have hb := Peel.enough budget h
    let t := Peel.step (3*R) b n
    have tn : t ≤ n := min_le_left _ _
    have tl : t ≤ (3*R) := by unfold t Peel.step; omega
    have tb : 4*t ≤ b+3 := by unfold t Peel.step; omega
    have test (a c : V) (p : Walk G.adj a c n) :
        Near S a c (n+(b+23)) ∨
        (Access S (T.centers 3) (n+3*((3*R)+5)) a ∧ Access S (T.centers 3) (n+3*((3*R)+5)) c) ∨
        Access S (T.centers 2) (t+5) a := by
      obtain ⟨z,u,v⟩ := divide p t tn
      have loc := T.probe hk t
      rcases loc _ _ _ u le_rfl with d|⟨g,_⟩
      · rcases ih (b-6) (by omega) v (by omega) (Peel.advance budget hb) with q|⟨l,r⟩
        · exact Or.inl ((d.trans q).weaken (by omega))
        obtain ⟨a',ha',l'⟩ := l
        have g : Near G a a' (t + (n-t+3*((3*R)+5))) :=
          (Near.trans (G := G) ⟨_,u,le_rfl⟩ (l'.lift T.sub))
        exact Or.inr (Or.inl ⟨(T.forest 3 (by decide) (by omega) a a' _ ha' g).more (by omega),
          r.more (by omega)⟩)
      exact Or.inr (Or.inr g)
    rcases test x y w with p|p|l
    · exact Or.inl p
    · exact Or.inr p
    rcases test y x (w.rev.mono fun _ _ e => G.symm e) with p|p|r
    · exact Or.inl p.flip
    · exact Or.inr p.symm
    have cross : Broken G S (T.centers 2) n 0 (t+5) 1 x y :=
      ⟨x,y,0,0,n,0,0,by omega,by decide,.refl _ _,⟨_,w,le_rfl⟩,.refl _ _,
        Near.refl _ _,Near.refl _ _,l,r⟩
    have cut : n+2*(t+5) ≤ (R+2*1+2)^2 := by nlinarith
    rcases resolve T.sub (T.forest 3 (by decide) (by omega))
      (T.bridge 2 (by decide) hk) cross cut with p|⟨u,v⟩
    · exact Or.inl (p.weaken (by simp [extra];omega))
    · exact Or.inr ⟨u.more (by simp [margin];omega),v.more (by simp [margin];omega)⟩
theorem square (hk : 2 ≤ K) (hr : 100000 ≤ R)
    (w : Walk G.adj x y n) (hn : n ≤ R^2+2) (hb : 48*n ≤ b^2) (bl : b ≤ 12*R) :
    Near S x y (n+(b+23)) ∨
    (Access S (T.centers 3) (n+10*R) x ∧ Access S (T.centers 3) (n+10*R) y) := by
  have fit : Peel.fits (3*R) b n := by
    simpa [Peel.fits,show b-4*(3*R)=0 by omega] using hb
  rcases T.quadratic hk w hn fit with h|⟨u,v⟩
  · exact Or.inl h
  exact Or.inr ⟨u.more (by omega),v.more (by omega)⟩
end Free
end Uniform36
