import Amplification.Detour
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
variable {V : Type*} {G H : SimpleGraph V} {P : Finset (V × V)}

lemma bypass {s t : V} {e : Sym2 V} (hn : ¬Requires H s t e) :
    (H.deleteEdges {e}).edist s t ≤ H.edist s t := by
  by_cases h : H.Reachable s t
  · have h' : ¬∀ w : H.Walk s t, w.length = H.dist s t → e ∈ w.edges :=
      fun he => hn ⟨h,he⟩
    push Not at h'
    obtain ⟨p,hp,he⟩ := h'
    have sub : ∀ f ∈ p.edges, f ∈ (H.deleteEdges {e}).edgeSet := by
      intro f hf
      rw [edgeSet_deleteEdges]
      exact ⟨p.edges_subset_edgeSet hf, fun hfe => he ((show f = e from hfe) ▸ hf)⟩
    simpa only [Walk.length_transfer,hp,h.coe_dist_eq_edist] using edist_le (p.transfer _ sub)
  · rw [edist_eq_top_of_not_reachable h]
    exact le_top

def Essential (G : SimpleGraph V) (P : Finset (V × V)) :=
  ∀ e ∈ G.edgeSet, ∃ p ∈ P, Requires G p.1 p.2 e

variable [Fintype V]

lemma smaller {e : Sym2 V} (sub : H ≤ G) (he : e ∈ G.edgeSet) (hn : e ∉ H.edgeSet) :
    H.edgeFinset.card < G.edgeFinset.card :=
  card_lt_card ⟨edgeFinset_mono sub,fun h => hn (mem_edgeFinset.mp (h (mem_edgeFinset.mpr he)))⟩

theorem minimal (G : SimpleGraph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P 0 ∧ Essential H P ∧
      ∀ L, Spans G L P 0 → H.edgeFinset.card ≤ L.edgeFinset.card := by
  have ex : ∃ n : ℕ, ∃ H, Spans G H P 0 ∧ H.edgeFinset.card = n :=
    ⟨_, G, ⟨le_rfl,by simp⟩, rfl⟩
  obtain ⟨H,hH,hn⟩ := Nat.find_spec ex
  have hm (L) (hL : Spans G L P 0) : H.edgeFinset.card ≤ L.edgeFinset.card :=
    hn.trans_le (Nat.find_min' ex ⟨L,hL,rfl⟩)
  refine ⟨H,hH,?_,hm⟩
  intro e he
  by_contra! bad
  let K := H.deleteEdges {e}
  have sub : K ≤ H := deleteEdges_le _
  have hs : Spans G K P 0 :=
    ⟨sub.trans hH.1,fun p hp => (bypass (bad p hp)).trans (hH.2 p hp)⟩
  apply (not_lt_of_ge (hm K hs))
  apply smaller sub he
  simp [K,edgeSet_deleteEdges]
end
end Amplification
