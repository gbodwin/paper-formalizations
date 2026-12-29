import Spanning.MinimalForest

namespace Spanning.Breadth
open Finset
variable {n : ℕ} {G H : Graph (Vertex n)} {x y z : Vertex n}

open Classical in
noncomputable def inside (G H : Graph (Vertex n)) (x : Vertex n) :=
  H.filter fun e => Reach G x e.1

theorem inside_iff {e : Edge n} :
    e ∈ inside G H x ↔ e ∈ H ∧ Reach G x e.1 := by
  classical
  exact mem_filter

theorem inside_le (G H : Graph (Vertex n)) (x : Vertex n) : inside G H x ⊆ H :=
  fun _ h => (inside_iff.mp h).1

theorem walk_inside (sub : H ⊆ G) (r : Reach H y z) (u : Reach G x y) :
    Reach (inside G H x) y z := by
  obtain ⟨l,w⟩ := r
  induction w with
  | nil => exact .refl _ _
  | edge g => exact .edge (inside_iff.mpr ⟨g,u⟩)
  | rev w ih =>
    have t : Reach H _ _ := ⟨_,w⟩
    exact (ih (u.trans (t.mono sub).symm)).symm
  | join w _ p q =>
    have t : Reach H _ _ := ⟨_,w⟩
    exact (p u).trans (q (u.trans (t.mono sub)))

theorem split_components (G H : Graph (Vertex n)) :
    univ.biUnion (inside G H) = H := by
  ext e
  refine ⟨fun m => ?_,fun m => ?_⟩
  · obtain ⟨v,_,a⟩ := mem_biUnion.mp m
    exact inside_le _ _ _ a
  · exact mem_biUnion.mpr ⟨e.1,mem_univ _,inside_iff.mpr ⟨m,.refl _ _⟩⟩

theorem forest_subset (h : IsForest G) (sub : H ⊆ G) : IsForest H := by
  intro e g
  obtain ⟨c,d,a⟩ := h e (sub g)
  exact ⟨c,d,fun f m => a f (sub m)⟩

theorem component_trees :
    (Spans G H ∧ IsForest H) ↔ H ⊆ G ∧
      ∀ x, IsForest (inside G H x) ∧ ∀ y, Reach G x y → Reach (inside G H x) x y := by
  constructor
  · rintro ⟨s,f⟩
    refine ⟨s.1,fun x => ⟨forest_subset f (inside_le ..),fun y r =>
      walk_inside s.1 ((s.2 x y).mp r) (.refl _ _)⟩⟩
  · rintro ⟨sub,h⟩
    refine ⟨⟨sub,fun x y => ⟨fun r => ((h x).2 y r).mono (inside_le ..),
      fun r => r.mono sub⟩⟩,?_⟩
    intro e a
    apply edge_cut
    intro r
    have b : e ∈ inside G H e.1 := inside_iff.mpr ⟨a,.refl _ _⟩
    apply indispensable (h e.1).1 b
    have u := walk_inside (G := G) (Subset.trans (erase_subset _ _) sub) r (Reach.refl G e.1)
    apply u.mono
    intro f g
    obtain ⟨m,v⟩ := inside_iff.mp g
    obtain ⟨ne,z⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨ne,inside_iff.mpr ⟨z,v⟩⟩

end Spanning.Breadth
