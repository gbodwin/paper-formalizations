import Unlayered.Spanners

namespace Unlayered
open SimpleGraph Finset
open scoped Classical
variable {V W : Type}

theorem map_dist {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (s t : V) :
    H.edist (f s) (f t) ≤ G.edist s t := by
  by_cases ht : G.edist s t = ⊤
  · rw [ht]; exact le_top
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top ht
  have h := (p.map f).edist_le
  rw [Walk.length_map,hp] at h
  exact h

theorem hard_relabel [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)) (b d : ℕ)
    (proof : ∀ H : SimpleGraph V, H ≤ G → (edges H).card ≤ b * Fintype.card V →
      ∃ p ∈ P, G.Reachable p.1 p.2 ∧ G.edist p.1 p.2 + d ≤ H.edist p.1 p.2) :
    ∃ (G' : Graph (Fintype.card V)) (Q : Finset (Fin (Fintype.card V) × Fin (Fintype.card V))),
       Q.card = P.card ∧ Hard G' Q b d := by
  let e := Fintype.equivFin V
  refine ⟨G.comap e.symm, P.image (Prod.map e e),card_image_of_injective _ ?_,?_⟩
  · intro a b he
    exact Prod.ext (e.injective (congrArg Prod.fst he)) (e.injective (congrArg Prod.snd he))
  intro H hH hs
  have hl : H.comap e ≤ G := by
    intro u v h
    have hh : G.Adj (e.symm (e u)) (e.symm (e v)) := hH h
    simpa using hh
  have he : (edges (H.comap e)).card = (edges H).card := (Iso.comap e H).card_edgeFinset_eq
  obtain ⟨p,hp,hr,hg⟩ := proof (H.comap e) hl (he.le.trans hs)
  let f := (Iso.comap e.symm G).symm.toHom
  let g := (Iso.comap e H).symm.toHom
  have h₁ : (G.comap e.symm).edist (e p.1) (e p.2) ≤ G.edist p.1 p.2 := map_dist f _ _
  have h₂ : (H.comap e).edist p.1 p.2 ≤ H.edist (e p.1) (e p.2) := by
    have hi : (H.comap e).edist (e.symm (e p.1)) (e.symm (e p.2)) ≤ H.edist (e p.1) (e p.2) :=
      map_dist g _ _
    simpa using hi
  exact ⟨_,mem_image_of_mem _ hp,hr.map f,(add_le_add_left h₁ _).trans (hg.trans h₂)⟩
end Unlayered
