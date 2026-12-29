import Amplification
open SimpleGraph Finset Amplification
open scoped Classical
namespace Consequences
noncomputable section
variable {V : Type} [Fintype V] {k : ℕ} {G H : SimpleGraph V}

def LongCycles (G : SimpleGraph V) (d : ℕ) :=
  ∀ x (w : G.Walk x x), w.IsCycle → d ≤ w.length

omit [Fintype V] in
lemma forced (hk : 0 < k) (hg : LongCycles G (2*k+2)) (le : H ≤ G)
    {x y : V} (adj : G.Adj x y) (short : H.edist x y ≤ G.edist x y + ↑(2*k-1 : ℕ)) :
    H.Adj x y := by
  rw [edist_eq_one_iff_adj.mpr adj, ← Nat.cast_one (R := ℕ∞), ← Nat.cast_add] at short
  obtain ⟨p,hp⟩ := (edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) short)).exists_walk_length_eq_dist
  have e := p.reachable.coe_dist_eq_edist
  rw [← e, ← hp, ENat.natCast_le_natCast] at short
  by_contra miss
  have cyc : (Walk.cons adj.symm (p.mapLe le)).IsCycle := by
    rw [Walk.cons_isCycle_iff,mapLe_edges,Sym2.eq_swap]
    exact ⟨(Walk.isPath_mapLe _).mpr (p.isPath_of_length_eq_dist hp),
      fun h => miss (p.edges_subset_edgeSet h)⟩
  have large := hg _ _ cyc
  rw [Walk.length_cons, Walk.length_mapLe] at large
  omega

theorem girth (G : SimpleGraph V) (hk : 0 < k) (hg : LongCycles G (2*k+2)) :
    ∃ P : Finset (V × V), P.card = G.edgeFinset.card ∧
      (∀ p ∈ P, G.Adj p.1 p.2) ∧ ∀ H, Spans G H P (2*k-1) → H = G := by
  have ex (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e := by
    induction e using Sym2.inductionOn with
    | hf x y => exact ⟨(x,y),rfl⟩
  choose f hf using ex
  have inj : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse (fun p : V × V => s(p.1,p.2)) f from hf)
  have ok (e) (he : e ∈ G.edgeFinset) : G.Adj (f e).1 (f e).2 := by
    change s((f e).1,(f e).2) ∈ G.edgeSet
    apply mem_edgeFinset.mp
    rwa [hf]
  refine ⟨G.edgeFinset.image f,card_image_of_injective _ inj,?_,?_⟩
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact ok e he
  intro H sp
  apply le_antisymm sp.1
  intro x y e
  have h : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr e
  have h' : s((f s(x,y)).1,(f s(x,y)).2) ∈ H.edgeSet :=
    forced hk hg sp.1 (ok _ h) (sp.2 _ (mem_image_of_mem _ h))
  rw [hf] at h'
  exact h'
end
end Consequences
