import Gap45
set_option autoImplicit false
namespace Hierarchy.Hop.Weighted
variable {V Q : Type} {G : Weighted V} {K l d N T : ℕ} {A : Cells G K}
  {P : A.Queries l Q} {q : Q} {x y : V} {H : Finset (V × V)}
  {n m i : ℕ}

theorem Cells.Queries.missed [Fintype Q] (P : A.Queries l Q)
    (long : ∀ e ∈ H, A.IsLong e.1 e.2) (small : H.card < Fintype.card Q) :
    ∃ q, Rail.Low P q H := by
  classical
  by_contra! b
  have existsEdge (q : Q) : ∃ e : ↥H, P.Own q e.val.1 e.val.2 := by
    have g := b q
    unfold Rail.Low at g
    push Not at g
    obtain ⟨u,v,h,w⟩ := g
    rcases h with h|h
    · exact ⟨⟨(u,v),h⟩,w⟩
    obtain ⟨d,p,t,i,j⟩ := w
    exact ⟨⟨(v,u),h⟩,d,p.symm,Ne.symm t,j,i⟩
  choose edge owner using existsEdge
  have inj : Function.Injective edge := by
    intro i j e
    have h := owner i
    rw [e] at h
    exact P.lemma44 (long _ (edge j).property) h (owner j)
  have := Fintype.card_le_of_injective edge inj
  rw [Fintype.card_coe] at this
  omega

/-- The original finite hopset tradeoff, prior to substituting
the number of query pairs or evaluating their common distance. -/
theorem tradeoff [Fintype Q] (P : A.Queries l Q) {β : ℕ} {ε : ℝ}
    (hl : 2 ≤ l) (paths : ∀ q, ∃ x y, Spine P q K x y)
    (small : 2*H.card < Fintype.card Q) (h : G.Hopset H β ε)
    (few : (2*K+1)*β ≤ (l-1)^K) :
    ∃ q x y, Spine P q K x y ∧
      2*((l+1)^(K-1):ℕ) ≤ ε*(G.cost x y 0:ℝ) := by
  obtain ⟨D,c,g,s⟩ := A.lemma43 h
  obtain ⟨q,u⟩ := P.missed g (c.trans_lt small)
  obtain ⟨x,y,t⟩ := paths q
  obtain ⟨i,m,w,v,a⟩ := s x y 0 t.direct
  have z : (G.cost x y 0:ℝ) + 2*((l+1)^(K-1):ℕ) ≤ (G.cost x y i:ℝ) := by
    exact_mod_cast t.lemma45 hl u w (v.trans few)
  exact ⟨q,x,y,t,by linarith only [a,z]⟩
end Hierarchy.Hop.Weighted
