import Walk13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
open scoped Classical
noncomputable section
namespace Walk13
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {γ : ℕ}

def Stage (G S : Graph V) (B : Set V) (γ : ℕ) :=
  ∀ x y n, Walk G.adj x y n → Near S x y (n+6*γ) ∨
    (Access G B (n+3*γ) x ∧ Access G B (n+3*γ) y)

omit [Fintype V] in
theorem Stage.more (h : Stage G (subgraph G E) B γ) (inc : E ⊆ D) :
    Stage G (subgraph G D) B γ :=
  fun x y n w => (h x y n w).imp_left fun a => a.lift (mono inc)

theorem purchase (base : Local G (subgraph G E) A 1 0 γ) (B : Set V) :
    ∃ D : Edges V, E ⊆ D ∧ D.card ≤ E.card + 2*((pairs G A B).card*(4*γ+1)) ∧
      Stage G (subgraph G D) B γ := by
  let pool := (Finset.univ : Finset (Edges V)).filter fun D =>
    E ⊆ D ∧ D.card ≤ E.card + (score G A B (2*γ) D).card
  have non : pool.Nonempty := ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image pool Finset.card non
  obtain ⟨h,hc⟩ := (Finset.mem_filter.mp hD).2
  have loc := baseMono base h
  have aux (u v : V) (hu : Access (subgraph G D) A γ u) (hv : Access (subgraph G D) A γ v)
      (m : ℕ) (p : Near G u v m) (bad : ¬Near (subgraph G D) u v (m+6*γ)) :
      Access G B (m+3*γ) u := by
    obtain ⟨n,l,w⟩ := p.min
    by_contra hn
    obtain ⟨F,he,hl,hs⟩ := extend loc hu hv w (fun a => hn (a.more (by omega)))
      (fun a => bad (a.weaken (by omega)))
    exact hl.not_ge (hmax F (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans he,by omega⟩))
  have c := score_le G A B (2*γ) D
  rw [show 2*(2*γ) = 4*γ by omega] at c
  refine ⟨D,h,hc.trans (Nat.add_le_add_left c _),?_⟩
  intro x y n w
  rcases intervals loc n w (by simp) with a|⟨s,t,i,j,m,k,l,eq,_,p,u,q,v,z,hs,ht⟩
  · exact Or.inl (a.weaken (by simp))
  by_cases b : Near (subgraph G D) s t (m+6*γ)
  · exact Or.inl (((v.trans b).trans z).weaken (by omega))
  obtain ⟨a,ha,g⟩ := aux s t hs ht m u b
  obtain ⟨d,hd,f⟩ := aux t s ht hs m u.flip (fun e => b e.flip)
  exact Or.inr ⟨⟨_,ha,(p.trans g).weaken (by omega)⟩,⟨_,hd,(q.flip.trans f).weaken (by omega)⟩⟩

end Walk13
end
