import Cap
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d e i n b : ℕ} {ε : ℝ}
theorem Cap.epsilon (T : Cap G S K R γ (2*γ)) (hg : 0 < γ) (hk : 2 ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : (4*(K:ℝ)+10)*γ/ε ≤ R)
    (w : Walk G.adj x y d) :
    ∃ e, Near S x y (d+e) ∧ (e:ℝ) ≤ ε*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1)) := by
  let l := ⌈(4*(K:ℝ)+10)*γ/ε⌉₊
  have hlo : 4 ≤ l := by
    have hg' : (1:ℝ) ≤ γ := by exact_mod_cast hg
    have h := (div_le_iff₀ he).mp (show (4*(K:ℝ)+10)*γ/ε ≤ l from Nat.le_ceil _)
    have h' : (4:ℝ) ≤ l := by
      nlinarith [mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ l) he']
    exact_mod_cast h'
  have hhi : l ≤ R := Nat.ceil_le.mpr hr
  cases K with
  | zero => omega
  | succ k =>
    obtain ⟨e,p,h⟩ := T.globalBound hg hlo hhi (by omega) _ _ _ w
    exact ⟨e,p,affine_epsilon hk hg he he' rfl h⟩
theorem Cap.profile (T : Cap G S K R γ (2*γ)) (hg : 0 < γ) (hk : 2 ≤ K)
    (hr : 4 ≤ R) (w : Walk G.adj x y d) (best : ∀ t, Near S x y (d+t) → e ≤ t) :
    Profile K R γ d e := by
  cases K with
  | zero => omega
  | succ k =>
    constructor
    · intro hd
      exact (best _ (T.stretch (by decide : 2 ≤ 2) (by omega) hg w hd)).trans
        (small_two hg _).2
    · intro hd
      obtain ⟨u,g,h⟩ := T.ratio hg (by decide : 2 ≤ 2) (by omega) w hd
      apply (Nat.mul_le_mul_left _ (best _ g)).trans
      apply h.trans
      linarith only [Nat.mul_le_mul_right d (small_two hg (k+1)).2]
    · intro hd
      obtain ⟨u,g,h⟩ := T.ratio hg (by decide : 2 ≤ 3) (by omega) w hd
      apply (best _ g).trans
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^(k+1) by positivity)
      linarith only [h,Nat.mul_le_mul_right d (small_three hg (k+1)).2]
    · intro l hl hR hd
      obtain ⟨u,g,h⟩ := T.plateau hg hl hR (by omega) _ _ _ w
      apply (Nat.mul_le_mul_left _ (best _ g)).trans
      linarith only [h,Nat.mul_le_mul_left (4*(l+2)*γ) hd]
    · intro l hl hR hd
      obtain ⟨u,g,h⟩ := T.globalBound hg hl hR (by omega) _ _ _ w
      apply (Nat.mul_le_mul_left _ (best _ g)).trans
      linarith only [h,Nat.mul_le_mul_left (4*(l+2)*γ) hd]
    · intro l hl hR
      obtain ⟨u,g,h⟩ := T.globalBound hg hl hR (by omega) _ _ _ w
      exact (Nat.mul_le_mul_left _ (best _ g)).trans h
    · intro ε he he' hR
      obtain ⟨u,g,h⟩ := T.epsilon hg hk he he' hR w
      exact (Nat.cast_le.mpr (best _ g)).trans h

theorem Cap.satisfies (T : Cap G S K R γ (2*γ)) (hg : 0 < γ) (hk : 2 ≤ K)
    (hr : 4 ≤ R) : Satisfies G.simple S.simple K R γ := by
  refine ⟨fun {_ _} h => T.sub _ _ h,?_⟩
  intro x y p
  have w := ((shortest_iff (G := G)).mpr ⟨p,rfl⟩).1
  obtain ⟨_,⟨_,u,_⟩,_⟩ := T.coarse hg (by decide : 2 ≤ 2) (by omega) _ _ _ w
  obtain ⟨q,_⟩ := toMathlib (G := S.simple) u
  refine ⟨⟨q⟩,T.profile hg hk hr w ?_⟩
  rintro t ⟨m,v,l⟩
  obtain ⟨q,hq⟩ := toMathlib (G := S.simple) v
  have := SimpleGraph.dist_le q
  omega

theorem Cap.twoEnds (T : Cap G S K R 1 2) (hk : 2 ≤ K) (hr : ℓ ≤ R)
    (w : Walk G.adj x y n) (hn : n ≤ ℓ^2) (budget : Peel.fits ℓ b n) :
    Near S x y (n+(b+23)) ∨
    (Access S (T.centers 3) (n+3*(ℓ+5)) x ∧ Access S (T.centers 3) (n+3*(ℓ+5)) y) := by
  induction b using Nat.strong_induction_on generalizing n x y with
  | h b ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      obtain ⟨_,rfl,rfl,_⟩ := line w
      exact Or.inl ((Near.refl _ _).weaken (by omega))
    have hb := Peel.enough budget h
    let t := Peel.step ℓ b n
    have tn : t ≤ n := min_le_left _ _
    have tl : t ≤ ℓ := by unfold t Peel.step; omega
    have tb : 4*t ≤ b+3 := by unfold t Peel.step; omega
    have test (a c : V) (p : Walk G.adj a c n) :
        Near S a c (n+(b+23)) ∨
        (Access S (T.centers 3) (n+3*(ℓ+5)) a ∧ Access S (T.centers 3) (n+3*(ℓ+5)) c) ∨
        Access S (T.centers 2) (t+5) a := by
      obtain ⟨z,u,v⟩ := divide p t tn
      have loc : Local G S (T.centers 2) t 6 (t+5) := by
        by_cases ht : t < 2
        · intro i j m r k
          rcases T.base i j m r (by omega) with d|⟨l,s⟩
          · exact Or.inl (d.weaken (by omega))
          have cross : Broken G S (T.centers 1) m 0 1 1 i j :=
            ⟨i,j,0,0,m,0,0,by omega,by decide,.refl _ _,⟨_,r,le_rfl⟩,.refl _ _,
            Near.refl _ _,Near.refl _ _,l,s⟩
          rcases resolve T.sub (T.forest 2 (by omega) (by omega))
            (T.bridge 1 (by decide) (by omega)) cross (by have := T.lower; simp; omega) with d|⟨g,f⟩
          · exact Or.inl (d.weaken (by simp [extra]))
          · exact Or.inr ⟨g.more (by simp [margin];omega),f.more (by simp [margin];omega)⟩
        simpa [complete,incomplete,margin,extra] using
          T.locality (by omega : 2 ≤ t) (tl.trans hr) (by decide) 1 (by omega)
      rcases loc _ _ _ u le_rfl with d|⟨g,_⟩
      · rcases ih (b-6) (by omega) v (by omega) (Peel.advance budget hb) with q|⟨l,r⟩
        · exact Or.inl ((d.trans q).weaken (by omega))
        obtain ⟨a',ha',l'⟩ := l
        have g : Near G a a' (t + (n-t+3*(ℓ+5))) :=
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
    have cut : n+2*(t+5) ≤ 4*1*R^2 := by nlinarith [T.lower]
    rcases resolve T.sub (T.forest 3 (by decide) (by omega))
      (T.bridge 2 (by decide) hk) cross cut with p|⟨u,v⟩
    · exact Or.inl (p.weaken (by simp [extra];omega))
    · exact Or.inr ⟨u.more (by simp [margin];omega),v.more (by simp [margin];omega)⟩
theorem Cap.sharpLocal (T : Cap G S K R 1 2) (_hl : 4 ≤ ℓ) (hr : ℓ ≤ R)
    (hi : 2 ≤ i) (hK : i ≤ K) :
    Local G S (T.centers (i+1)) (ℓ^i) (Peel.cost ℓ i) (incl ℓ 1 i) := by
  induction i,hi using Nat.le_induction with
  | base =>
    intro x y n w hn
    rcases T.twoEnds hK hr w hn (Peel.start hn) with h|⟨l,r⟩
    · exact Or.inl h
    have e : incl ℓ 1 2 = ℓ^2+3*(ℓ+5) := by
      norm_num [incl,incomplete,margin]
    exact Or.inr ⟨l.more (by rw [e];omega),r.more (by rw [e];omega)⟩
  | succ i hi ih =>
    intro x y n w hn
    have e : Peel.cost ℓ (i+1) = ℓ*Peel.cost ℓ i + 4*incl ℓ 1 i := by
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [Peel.cost]
    rw [e]
    have cut : n+2*incl ℓ 1 i ≤ 4*1*R^(i+1) :=
      (Nat.add_le_add_right hn _).trans (capBound hr T.lower (by decide : 0 < 1) (by decide : 2 = 2*1) i)
    rcases intervals (ih (by omega)) ℓ w (by rw [← pow_succ'];exact hn) with g|g
    · exact Or.inl (g.weaken (by omega))
    rcases resolve T.sub (T.forest (i+1+1) (by omega) (by omega))
      (T.bridge (i+1) (by omega) hK) g cut with d|⟨l,r⟩
    · have a : extra 1 (i+1) = 0 := by simp [extra,show i ≠ 0 by omega]
      have := Nat.mul_le_mul_right (Peel.cost ℓ i) (Nat.sub_le ℓ 1)
      exact Or.inl (d.weaken (by omega))
    have a : n+3*incl ℓ 1 i+margin 2 (i+1) ≤ incl ℓ 1 (i+1) := by
      unfold incl
      rw [incomplete,show 2*1=2 by decide];omega
    exact Or.inr ⟨l.more a,r.more a⟩

theorem Cap.sharpBlock (T : Cap G S K R 1 2) (hk : 2 ≤ K) (hl : 4 ≤ ℓ)
    (hr : ℓ ≤ R) (w : Walk G.adj x y n) (hn : n ≤ ℓ^K) :
    Near S x y (n+Peel.cost ℓ K) := by
  rcases T.sharpLocal hl hr hk le_rfl _ _ _ w hn with h|⟨⟨a,h,_⟩,_⟩
  · exact h
  rw [T.top] at h
  contradiction

theorem Cap.sharpAffine (T : Cap G S K R 1 2) (hk : 2 ≤ K) (hl : 4 ≤ ℓ)
    (hr : ℓ ≤ R) :
    Affine G S (ℓ*(ℓ-3)) (4*K*(ℓ+2)) (4*K*(ℓ+2)*ℓ^K) := by
  apply concat (p := ℓ^K) (by positivity)
  · exact fun _ _ w => ⟨_,T.sharpBlock hk hl hr w le_rfl,Peel.cost_bound hl hk⟩
  · intro a b d w hd
    exact ⟨_,T.sharpBlock hk hl hr w hd,(Peel.cost_bound hl hk).trans (Nat.le_add_left _ _)⟩
open Peel
theorem Cap.sharp (T : Cap G S K R 1 2) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Sharp G.simple S.simple K R := by
  have init := T.satisfies (by decide) hk hr
  have block (x y) (q : G.simple.Reachable x y) (ℓ) (hl : 4 ≤ ℓ) (hu : ℓ ≤ R)
      (hd : G.simple.dist x y ≤ ℓ^K) :
      S.simple.dist x y ≤ G.simple.dist x y + Peel.cost ℓ K := by
    have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
    obtain ⟨_,p,l⟩ := T.sharpBlock hk hl hu w hd
    obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
    exact (SimpleGraph.dist_le v).trans (hv.trans_le l)
  refine ⟨init,block,?_,?_⟩
  · intro x y q h
    let d := G.simple.dist x y
    let e := S.simple.dist x y - d
    have de : (S.simple.dist x y:ℝ) ≤ d+(e:ℝ) := by
      exact_mod_cast (show S.simple.dist x y ≤ d+e by unfold e; omega)
    apply de.trans
    apply add_le_add_right
    by_cases a : 4^K ≤ d
    · obtain ⟨hl,hu,hb⟩ := ceiling hk a h
      have u := block x y q _ hl hu hb
      apply Peel.convert hk a hl (Nat.le_ceil _) (Nat.ceil_lt_add_one
        (by unfold root; positivity : (0:ℝ) ≤ root K d)).le
      exact Nat.sub_le_iff_le_add'.mpr u
    change (e:ℝ) ≤ coefficient K d * (d:ℝ)^(1-1/(K:ℝ))
    rw [coefficient,ite_eq_right a]
    rcases Nat.eq_zero_or_pos d with z|z
    · have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
      obtain ⟨f,u,v,_⟩ := line w
      have eq : x=y := by change f d = y at v; rw [z,u] at v; exact v
      have he : e=0 := by simp [e,eq]
      rw [he,Nat.cast_zero]
      positivity
    have ez : e ≤ Peel.cost 4 K :=
      Nat.sub_le_iff_le_add'.mpr (block x y q 4 (by decide) hr (le_of_not_ge a))
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast z
    have h2 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have he : 0 ≤ 1-1/(K:ℝ) :=
      sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h2).trans (by norm_num))
    exact (Nat.cast_le (α := ℝ) |>.mpr ez).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow h1 he))
  · intro x y q
    have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
    obtain ⟨u,⟨_,p,l⟩,hu⟩ := T.sharpAffine hk hr le_rfl _ _ _ w
    obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
    have h := (SimpleGraph.dist_le v).trans (hv.trans_le l)
    rw [Nat.mul_add]
    exact (Nat.mul_le_mul_left _ (show S.simple.dist x y-G.simple.dist x y ≤ u by omega)).trans hu
end
end Hierarchy.Upper
