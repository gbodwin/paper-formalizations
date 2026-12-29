import Spanning.SolidFrame

namespace Spanning.Lower.Exposure.Layout
open Finset
variable {n b s : ℕ} {V : Type} [Fintype V]
    (L : Layout n b V s) (r : Vertex n) (i : Fin s) (X : Board b V s)

theorem to_hub (x : Vertex n) :
    Reach (L.joined r i X) x (L.hub i (L.owner x)) := by
  by_cases eq : x = L.hub i (L.owner x)
  · rw [← eq];exact Reach.refl _ x
  apply Packed.reachable_key
  exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ x,eq⟩)))

theorem to_gate (j : Fin b) : Reach (L.joined r i X) r (L.gate r i j) := by
  by_cases eq : r = L.gate r i j
  · rw [← eq];exact Reach.refl _ r
  apply Packed.reachable_key
  exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ j,eq⟩)))

theorem wire_hubs (j : Fin b) (a u : PortPair V s)
    (m : key (L.wire j a u).1 (L.wire j a u).2 ∈ L.graph X) :
    Reach (L.joined r i X) (L.hub i (j,a.1)) (L.hub i (j,u.1)) := by
  have edge := Packed.reachable_key (mem_union_left (L.spokes r i) m)
  have t := ((L.to_hub r i X _).symm.trans edge).trans (L.to_hub r i X _)
  simpa only [wire,L.on_label] using t

theorem mate_hubs (j : Fin b) (a : PortPair V s) :
    Reach (L.joined r i X) (L.hub i (j,a.1)) (L.hub i (j,((X j).M.mate a).1)) := by
  have m : L.image X (j,a) ∈ L.graph X := mem_image_of_mem _ (mem_univ _)
  simp only [image,edge,reply] at m
  by_cases lt : L.rank a < L.rank ((X j).M.mate a) <;> simp only [lt,ite_true,ite_false] at m
  · exact L.wire_hubs r i X j _ _ m
  · exact (L.wire_hubs r i X j _ _ m).symm

theorem reach_all (live : ∀ j, (X j).M.Solid) (x : Vertex n) :
    Reach (L.joined r i X) r x := by
  classical
  let j := (L.owner x).1
  let f := fun v => decide (Reach (L.joined r i X) r (L.hub i (j,v)))
  have mono (a : PortPair V s) : f a.1 = f ((X j).M.mate a).1 := by
    have t := L.mate_hubs r i X j a
    have eq : Reach (L.joined r i X) r (L.hub i (j,a.1)) ↔
        Reach (L.joined r i X) r (L.hub i (j,((X j).M.mate a).1)) :=
      ⟨fun w => w.trans t,fun w => w.trans t.symm⟩
    simp only [f,eq]
  have z : f (L.owner x).2 = true := by
    rw [live j f mono _ (L.owner r).2]
    exact decide_eq_true (L.to_gate r i X j)
  exact Reach.trans (of_decide_eq_true z) (L.to_hub r i X x).symm

theorem full_connected (live : ∀ j, (X j).M.Solid) (x y : Vertex n) :
    Reach (L.full r i X).graph x y :=
  (L.reach_all r i X live x).symm.trans (L.reach_all r i X live y)

end Spanning.Lower.Exposure.Layout
