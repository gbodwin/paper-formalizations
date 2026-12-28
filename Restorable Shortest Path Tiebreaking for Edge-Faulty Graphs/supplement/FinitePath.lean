import Observation
namespace IndependentDepth
open RestorableShortestPaths AppendixTree Comb Lower
variable {ds : List ℕ} {p : Leaf ds}

theorem projection {q : Route (Vertex ds)} (w : Walk (finite ds) (root p) (tip p) q)
    (h : Simple (tip p) q) : q.map forget = p.path := by
  have path := forget_walk p (F:=[]) w
  have inj : Function.Injective (fun u : Vertex ds => u.val) := fun _ _ e => Subtype.ext e
  have simple := List.Nodup.map inj h
  apply unique p
  · simpa only [Graph.without_nil, root_val, tip_val] using path
  · unfold Simple vertices
    simpa only [vertices,List.map_append,List.map_map,List.map_singleton,tip_val,
      Function.comp_def,forget] using simple

theorem one_route (p : Leaf ds) :
    ∃! q : Route (Vertex ds), Walk (finite ds) (root p) (tip p) q ∧ Simple (tip p) q := by
  have lift : Walk (finite ds) (root p) (tip p) (p.path.map (promote p)) :=
    lift_walk p (F:=[]) (by simp [Valid]) (route p)
  obtain ⟨q,h⟩ := lift.reach.shortest
  refine ⟨q,⟨h.walk,h.simple⟩,?_⟩
  intro r hr
  have eq := (projection hr.1 hr.2).trans (projection h.walk h.simple).symm
  have inj : Function.Injective (@forget ds) := by
    intro e f he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  exact List.map_injective_iff.mpr inj eq

theorem actual (p : Leaf ds) :
    distance (finite ds) (root p) (tip p) = some ds.sum := by
  obtain ⟨q,⟨w,h⟩,_⟩ := one_route p
  obtain ⟨r,short⟩ := w.reach.shortest
  rw [short.distance]
  apply congrArg some
  simpa only [List.length_map,uniform_path_length] using
    congrArg List.length (projection short.walk short.simple)

theorem exists_leaf {d : ℕ} (w : IndependentObservation.Exact (d::ds)) : Nonempty (Leaf (d::ds)) := by
  obtain ⟨t,ht,h⟩ := IndependentObservation.parameters _ w
  exact h.symm ▸ (show Nonempty (Leaf (widths t (d::ds).length)) from ⟨firstLeaf ht _⟩)

#print axioms actual
#print axioms one_route
end IndependentDepth
