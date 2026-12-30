import Balance30
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Preliminary
variable {V : Type} {G S : Graph V} {E D : Edges V}
  {A B : Set V} {x y : V} {K R L ℓ C I n : ℕ}

def Pivot (G S : Graph V) (A : Set V) (L : ℕ) :=
  ∀ n ≤ L, ∀ x, Access G A n x → Access S A n x

theorem clipped [Fintype V] (G : Graph V) (A : Set V) (L : ℕ) :
    ∃ E : Edges V, E.card ≤ Fintype.card V ∧ Pivot G (subgraph G E) A L := by
  choose p hp using next_step G A
  let U := Finset.univ.filter (fun x => x ∉ A ∧ Access G A L x)
  let E := U.image fun x => (x,p x)
  refine ⟨E,Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans Finset.card_univ.le),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m x hx
    by_cases h : x ∈ A
    · exact ⟨x,h,(Near.refl _ _).weaken (by omega)⟩
    obtain ⟨adj,hn,g⟩ := hp x n h hx
    obtain ⟨v,hv,w⟩ := ih (n-1) (by omega) (by omega) _ g
    have u : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hx.more m⟩
    have e : (subgraph G E).adj x (p x) :=
      ⟨adj,Or.inl (Finset.mem_image.mpr ⟨x,u,rfl⟩)⟩
    exact ⟨v,hv,((AdjNear e).trans w).weaken (by omega)⟩

theorem pivotLift (p : Pivot G (subgraph G E) A L) (s : E ⊆ D) :
    Pivot G (subgraph G D) A L := by
  intro n h x r
  obtain ⟨u,g,j⟩ := p n h x r
  exact ⟨u,g,j.lift (Upper.mono s)⟩

theorem closeGap (hs : ∀ x y, S.adj x y → G.adj x y)
    (pivot : Pivot G S B L) (join : Join G S A B L 0 0)
    (w : Broken G S A n C I ℓ x y) (bound : n + 2*I ≤ L) (room : C=0 ∨ n+3*I≤L) :
    Near S x y (n+((ℓ-1)*C+4*I)) ∨
      (Access S B (n+3*I) x ∧ Access S B (n+3*I) y) := by
  obtain ⟨s,t,i,j,m,p,q,h,k,g,u,v,sg,sv,⟨a,ha,l⟩,⟨z,hz,r⟩⟩ := w
  have gl := l.lift hs
  have gr := r.lift hs
  have gz : Near G a z (m+2*I) :=
    ((gl.flip.trans u).trans gr).weaken (by omega)
  rcases join a ha z hz _ (show m+2*I ≤ L by omega) gz with mid|⟨l',r'⟩
  · have hpc := Nat.mul_le_mul_right C (show p+q ≤ ℓ-1 by omega)
    rw [Nat.add_mul] at hpc
    exact Or.inl ((((sg.trans l).trans mid).trans (r.flip.trans sv)).weaken (by omega))
  by_cases b : C=0
  case neg =>
    have h1 := room.resolve_left b
    obtain ⟨a1,ha1,w1⟩ := l'
    obtain ⟨b1,hb1,w2⟩ := r'
    exact Or.inr ⟨pivot _ h1 x ⟨a1,ha1,((g.trans gl).trans w1).weaken (by omega)⟩,
      pivot _ h1 y ⟨b1,hb1,((v.flip.trans gr).trans w2).weaken (by omega)⟩⟩
  subst C; simp only [mul_zero,add_zero] at sg sv
  obtain ⟨a',ha',w⟩ := pivot _ (by omega : m+2*I+0≤L) a l'
  obtain ⟨b',hb',j'⟩ := pivot _ (by omega : m+2*I+0≤L) z r'
  exact Or.inr ⟨⟨a',ha',((sg.trans l).trans w).weaken (by omega)⟩,
    ⟨b',hb',((sv.flip.trans r).trans j').weaken (by omega)⟩⟩


theorem pivotRoom (hl : 5≤ℓ) (i : ℕ) :
    ℓ^(i+2)+3*incomplete ℓ 1 0 (i+1) ≤ (ℓ+2)^(i+2) := by
  induction i with
  | zero => norm_num [incomplete,margin];nlinarith
  | succ i ih =>
    have u : ℓ^(i+1) ≤ incomplete ℓ 1 0 (i+1) := by rw [incomplete];omega
    have m := Nat.mul_le_mul_left (ℓ+2) ih
    have z := Nat.mul_le_mul_left ℓ u
    have w := Nat.mul_le_mul_right (incomplete ℓ 1 0 (i+1)) hl
    rw [incomplete,pow_succ' ℓ (i+2),pow_succ' (ℓ+2) (i+2)]
    simp only [margin,Nat.succ.injEq,Nat.succ_ne_zero,ite_false,add_zero]
    rw [pow_succ' ℓ (i+1)] at m ⊢
    linarith only [m,z,w,Nat.zero_le (incomplete ℓ 1 0 (i+1))]

end Preliminary
end
