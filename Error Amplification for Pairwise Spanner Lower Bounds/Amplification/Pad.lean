import Amplification.Threshold
open SimpleGraph Finset
namespace Amplification.Threshold
open scoped Classical
noncomputable section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {f : V ↪ W}

lemma pull (sub : H ≤ G.map f) {x y : V} {a b : W} (p : H.Walk a b)
    (hx : a = f x) (hy : b = f y) :
    ∃ q : (SimpleGraph.comap f H).Walk x y, q.length = p.length := by
  induction p generalizing x with
  | nil =>
    have e := f.injective (hx.symm.trans hy)
    subst x
    exact ⟨.nil,rfl⟩
  | cons e p ih =>
    obtain ⟨_,u,_,_,hu⟩ := (map_adj ..).mp (sub e)
    obtain ⟨q,hq⟩ := ih hu.symm hy
    have ha : (SimpleGraph.comap f H).Adj x u := by rw [comap_adj,← hx,hu]; exact e
    exact ⟨.cons ha q,by rw [Walk.length_cons,hq,Walk.length_cons]⟩

lemma reflect (sub : H ≤ G.map f) (x y : V) :
    (SimpleGraph.comap f H).edist x y ≤ H.edist (f x) (f y) := by
  by_cases h : H.Reachable (f x) (f y)
  · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
    obtain ⟨q,hq⟩ := pull sub p (x := x) (y := y) rfl rfl
    exact (edist_le q).trans_eq (by rw [hq,hp])
  · rw [edist_eq_top_of_not_reachable h]; exact le_top

lemma preserve (G : SimpleGraph V) (f : V ↪ W) (x y : V) :
    (G.map f).edist (f x) (f y) = G.edist x y := by
  apply le_antisymm
  · by_cases h : G.Reachable x y
    · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
      let g : G →g G.map f := ⟨f,fun e => map_adj_apply.mpr e⟩
      exact (edist_le (p.map g)).trans_eq (by rw [Walk.length_map,hp])
    · rw [edist_eq_top_of_not_reachable h]; exact le_top
  · have h : SimpleGraph.comap f (G.map f) ≤ G := fun _ _ e => map_adj_apply.mp e
    exact (edist_anti h).trans (reflect (le_refl _) x y)

variable [Fintype V] [Fintype W]
omit [Fintype W] in
lemma map_count (G : SimpleGraph V) (f : V ↪ W) [Fintype (G.map f).edgeSet] :
    (G.map f).edgeFinset.card = G.edgeFinset.card := by
  have eq : (G.map f).edgeFinset = G.edgeFinset.image f.sym2Map := by
    rw [← coe_inj,coe_edgeFinset,coe_image,coe_edgeFinset,edgeSet_map]
  rw [eq,card_image_of_injective _ f.sym2Map.injective]

lemma pad {N D b m : ℕ} (G : SimpleGraph V) (hn : Fintype.card V ≤ N)
    (lb : ∀ H, LongSpans G H D b → m ≤ H.edgeFinset.card) :
    ∃ F : SimpleGraph (Fin N), F.edgeFinset.card = G.edgeFinset.card ∧
      ∀ H, LongSpans F H D b → m ≤ H.edgeFinset.card := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin N) by simpa)
  refine ⟨G.map f,?_,?_⟩
  · rw [map_count]
  intro H h
  have hs : LongSpans G (SimpleGraph.comap f H) D b := by
    refine ⟨fun _ _ e => map_adj_apply.mp (h.1 e),?_⟩
    intro x y hd
    rw [← preserve G f] at hd ⊢
    exact (reflect h.1 x y).trans (h.2 _ _ hd)
  apply (lb _ hs).trans
  have hsub := card_le_card (edgeFinset_mono (map_comap_le f H))
  rw [map_count] at hsub
  exact hsub
end
end Amplification.Threshold
