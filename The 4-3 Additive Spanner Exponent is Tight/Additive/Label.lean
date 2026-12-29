import Additive.Main
namespace AdditiveLB
open SimpleGraph
variable {U W : Type}

private theorem hom_bound {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) (x y : U) : H.edist (f x) (f y) ≤ G.edist x y := by
  apply le_iInf
  intro w
  simpa only [Walk.length_map] using (w.map f).edist_le

theorem pull_dist (e : U ≃ W) (G : SimpleGraph W) (x y : U) :
    (G.comap e.toEmbedding).edist x y = G.edist (e x) (e y) := by
  let f : G.comap e.toEmbedding →g G := ⟨e,fun {_ _} h ↦ h⟩
  let g : G →g G.comap e.toEmbedding := ⟨e.symm,fun {_ _} h ↦ by simpa using h⟩
  refine le_antisymm ?_ (hom_bound f x y)
  have t := hom_bound g (e x) (e y)
  change (G.comap e.toEmbedding).edist (e.symm (e x)) (e.symm (e y)) ≤ _ at t
  simpa only [Equiv.symm_apply_apply] using t

theorem push_dist (e : U ≃ W) (G : SimpleGraph U) (x y : U) :
    (G.map e.toEmbedding).edist (e x) (e y) = G.edist x y := by
  rw [← pull_dist, comap_map_eq]

theorem relabel [Fintype U] [Fintype W] {s a : ℝ} (e : U ≃ W)
    (h : Hard U s a) : Hard W s a := by
  classical
  obtain ⟨⟨G,sp⟩,code⟩ := h
  constructor
  · refine ⟨G.map e.toEmbedding,fun H sub small ↦ ?_⟩
    have sub' := comap_monotone e.toEmbedding sub
    rw [comap_map_eq] at sub'
    have same : Nat.card (H.comap e.toEmbedding).edgeSet = Nat.card H.edgeSet := by
      rw [← map_symm,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
        ← edgeFinset_card,← edgeFinset_card,card_edgeFinset_map]
    obtain ⟨x,y,d,g,l,u,t⟩ := sp _ sub' (by rwa [same])
    rw [pull_dist] at u
    exact ⟨e x,e y,d,g,(push_dist e G x y).trans l,u,t⟩
  · intro b hb encode decode
    obtain ⟨H,bad⟩ := code b hb (fun H ↦ encode (H.map e.toEmbedding))
      (fun w x y ↦ decode w (e x) (e y))
    refine ⟨H.map e.toEmbedding,fun ok ↦ bad ?_⟩
    intro x y
    have z := ok (e x) (e y)
    rw [push_dist] at z
    exact z

theorem labelled {s e : ℝ} (h : Family s e) (C D : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (n₀ : ℕ) : ∃ n ≥ n₀, Hard (Fin n) (C * (n : ℝ)^s) (D * (n : ℝ)^e) := by
  obtain ⟨W,all⟩ := h
  obtain ⟨i,hi⟩ := all C D hc hd
  obtain ⟨fin,lo,hh⟩ := hi (i+n₀) (by omega)
  let := Fintype.ofFinite (W (i+n₀))
  rw [Nat.card_eq_fintype_card] at lo hh
  exact ⟨_,by exact le_trans (Nat.le_add_left n₀ i) lo,relabel (Fintype.equivFin _) hh⟩

end AdditiveLB
