import Hierarchy.FullBudget
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y : V} {ℓ K R n b : ℕ}

theorem Layers.firstProbe (T : Layers G S K R 1 2) (hk : 2 ≤ K)
    (ht : ℓ ≤ R+2) : Local G S (T.centers 2) ℓ 6 (ℓ+5) := by
  intro x y n w hn
  rcases intervals T.base ℓ w (by simpa using hn) with p|p
  · exact Or.inl (p.weaken (by simp))
  rcases resolve T.sub (T.forest 2 (by decide) (by omega)) (T.bridge 1 (by decide) (by omega))
    p (by simp; omega) with d|⟨g,f⟩
  · exact Or.inl (d.weaken (by simp [extra]))
  · exact Or.inr ⟨g.more (by simp [margin];omega),f.more (by simp [margin];omega)⟩

theorem Layers.longEnds (T : Layers G S K R 1 2) (hk : 2 ≤ K)
    (w : Walk G.adj x y n) (hn : n ≤ (R*(R+6)+2)) (budget : Peel.fits (R+2) b n) :
    Near S x y (n+(b+20)) ∨
    (Access S (T.centers 3) (n+3*(R+7)) x ∧ Access S (T.centers 3) (n+3*(R+7)) y) := by
  induction b using Nat.strong_induction_on generalizing n x y with
  | h b ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      obtain ⟨_,rfl,rfl,_⟩ := line w
      exact Or.inl ((Near.refl _ _).weaken (by omega))
    have hb := Peel.enough budget h
    let t := FullBlock.probe (R+2) b n
    have tn : t ≤ n := min_le_left _ _
    have tl : t ≤ R+2 := by unfold t FullBlock.probe; omega
    have tb : 4*t ≤ b := by unfold t FullBlock.probe; omega
    have test (a c : V) (p : Walk G.adj a c n) :
        Near S a c (n+(b+20)) ∨
        (Access S (T.centers 3) (n+3*(R+7)) a ∧ Access S (T.centers 3) (n+3*(R+7)) c) ∨
        Access S (T.centers 2) (t+5) a := by
      obtain ⟨z,u,v⟩ := divide p t tn
      have loc := T.firstProbe hk tl
      rcases loc _ _ _ u le_rfl with d|⟨g,_⟩
      · rcases ih (b-6) (by omega) v (by omega) (FullBlock.advance budget hb) with q|⟨l,r⟩
        · exact Or.inl ((d.trans q).weaken (by omega))
        obtain ⟨a',ha',l'⟩ := l
        have g : Near G a a' (t + (n-t+3*(R+7))) :=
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
end Hierarchy.Upper
