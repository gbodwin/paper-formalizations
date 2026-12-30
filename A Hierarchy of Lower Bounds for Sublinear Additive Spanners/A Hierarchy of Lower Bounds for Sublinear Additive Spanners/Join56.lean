import Colors56
set_option autoImplicit false
open Hierarchy Hierarchy.High Hierarchy.Upper Terminal Finset
open scoped Classical
noncomputable section
namespace Ring56
variable {γ n m : ℕ} {V X Y : Type} {G : Graph V} {H : Graph X} {U : Finset V}

open scoped Fin.NatCast

variable [Fintype V] [Fintype X] {S T : Finset V} {L M : Finset X}

theorem keptServes (G : Graph V) (S T : Finset V) (γ : ℕ) : Serves (keep G S T γ) S T γ := by
  intro x y e
  obtain ⟨u,a,v,b,p,h,l,z⟩ := (mem_filter.mp (show s(x,y) ∈ kept G S T γ from e)).2
  have use : ∀ e ∈ p.edges, e ∈ (keep G S T γ).simple.edgeSet := by
    intro f m
    apply SimpleGraph.mem_edgeFinset.mp
    rw [kept_eq]
    exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet m),u,a,v,b,p,h,l,m⟩
  exact ⟨u,a,v,b,p.transfer _ use,h.transfer use,by rw [p.length_transfer,l],
    by rw [p.edges_transfer];exact z⟩

def join (G : Graph V) (H : Graph X) := input (G.simple ⊕g H.simple)

theorem joint (g : Tall G γ) (h : Tall H γ) : Tall (join G H) γ := by
  apply tall_of_lower
  intro W d n
  obtain ⟨x,p⟩ := n
  cases x with
  | inl x =>
    let U := univ.filter (fun y : V => Sum.inl y ∈ W)
    have w : Thick G U := by
      intro y a z
      obtain ⟨r,m,e,q⟩ := d _ (mem_filter.mp a).2 (.inl z)
      cases r with
      | inl r => exact ⟨r,mem_filter.mpr ⟨mem_univ _,m⟩,e,fun k => q (congrArg _ k)⟩
      | inr r => change false = true at e; contradiction
    apply (atLeast g w ⟨_,mem_filter.mpr ⟨mem_univ _,p⟩⟩).trans
    exact card_le_card_of_injOn Sum.inl (fun _ m => (mem_filter.mp m).2) Sum.inl_injective.injOn
  | inr x =>
    let U := univ.filter (fun y : X => Sum.inr y ∈ W)
    have w : Thick H U := by
      intro y a z
      obtain ⟨r,m,e,q⟩ := d _ (mem_filter.mp a).2 (.inr z)
      cases r with
      | inr r => exact ⟨r,mem_filter.mpr ⟨mem_univ _,m⟩,e,fun k => q (congrArg _ k)⟩
      | inl r => change false = true at e; contradiction
    apply (atLeast h w ⟨_,mem_filter.mpr ⟨mem_univ _,p⟩⟩).trans
    exact card_le_card_of_injOn Sum.inr (fun _ m => (mem_filter.mp m).2) Sum.inr_injective.injOn

omit [Fintype V] [Fintype X] in
theorem combine (g : Serves G S T γ) (h : Serves H L M γ) :
    Serves (join G H) (S.disjSum L) (T.disjSum M) γ := by
  intro x y e
  cases x <;> cases y
  · let f : G.simple →g (join G H).simple := ⟨Sum.inl,fun {_ _} a => a⟩
    obtain ⟨u,a,v,b,p,i,l,w⟩ := g _ _ e
    refine ⟨.inl u,by simpa using a,.inl v,by simpa using b,p.map f,
      SimpleGraph.Walk.IsPath.map (f:=f) Sum.inl_injective i,(p.length_map f).trans l,?_⟩
    rw [SimpleGraph.Walk.edges_map]
    exact List.mem_map.mpr ⟨_,w,rfl⟩
  · change false = true at e; contradiction
  · change false = true at e; contradiction
  · let f : H.simple →g (join G H).simple := ⟨Sum.inr,fun {_ _} a => a⟩
    obtain ⟨u,a,v,b,p,i,l,w⟩ := h _ _ e
    refine ⟨.inr u,by simpa using a,.inr v,by simpa using b,p.map f,
      SimpleGraph.Walk.IsPath.map (f:=f) Sum.inr_injective i,(p.length_map f).trans l,?_⟩
    rw [SimpleGraph.Walk.edges_map]
    exact List.mem_map.mpr ⟨_,w,rfl⟩

theorem exactJoin (g : Tall G γ) (hg : 0<γ) :
    (join G (loop γ)).simple.egirth=↑(2*γ+2:ℕ) := by
  apply le_antisymm _ (joint g tall)
  obtain ⟨x,p,i,l⟩ := circle (2*γ+2) (by omega)
  let f : SimpleGraph.cycleGraph (2*γ+2) →g (join G (loop γ)).simple :=
    ⟨Sum.inr,fun {_ _} a => a⟩
  have h := (SimpleGraph.Walk.IsCycle.map (f:=f) Sum.inr_injective i).egirth_le_length
  rwa [SimpleGraph.Walk.length_map,l] at h

theorem countJoin (G : Graph V) (H : Graph X) :
    G.simple.edgeFinset.card ≤ (join G H).simple.edgeFinset.card := by
  apply card_le_card_of_injOn (Sym2.map Sum.inl) _ (Sym2.map.injective Sum.inl_injective).injOn
  intro e
  induction e using Sym2.ind with
  | _ x y => exact fun m => SimpleGraph.mem_edgeFinset.mpr (show G.simple.Adj x y from SimpleGraph.mem_edgeFinset.mp m)

end Ring56
end
