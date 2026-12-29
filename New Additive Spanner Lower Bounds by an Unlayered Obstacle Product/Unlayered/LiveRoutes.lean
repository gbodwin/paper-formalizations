import Unlayered.Unpruned
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config) (a : C.Demand)

theorem supported {u v : C.Node} (p : C.product.Walk u v) (hu : u ∈ C.active) :
    ∀ w ∈ p.support, w ∈ C.active := by
  induction p with
  | nil => simpa
  | @cons u v t e p ih =>
    intro w hw
    rw [Walk.support_cons,List.mem_cons] at hw
    rcases hw with rfl|hw
    · exact hu
    exact ih (.inr ((C.product.mem_support).mpr ⟨_,e.symm⟩)) w hw

def livePath : C.pruned.Walk (C.livePair a).1 (C.livePair a).2 :=
  (C.path a).induce C.active (C.supported (C.path a) (.inl (C.mark_core (C.port_mark ..))))

def originalPath : C.original.Walk (C.livePair a).1 (C.livePair a).2 :=
  (C.livePath a).mapLe C.restored

theorem lift_back : (C.livePath a).map (Embedding.induce C.active).toHom = C.path a :=
  Walk.map_induce (C.path a) _

theorem original_length : (C.originalPath a).length = (C.path a).length := by
  erw [originalPath,Walk.length_mapLe,← C.lift_back a,Walk.length_map]
  rfl

theorem original_simple (hp : (C.path a).IsPath) : (C.originalPath a).IsPath := by
  apply Walk.IsPath.mapLe
  apply Walk.IsPath.of_map (f := (Embedding.induce C.active).toHom)
  rw [C.lift_back a]
  exact hp

theorem same_edges {V : Type} {G H : SimpleGraph V} (h : G ≤ H) {u v : V}
    (p : G.Walk u v) : (p.mapLe h).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change _ :: (p.mapLe h).edges = _ :: p.edges
    rw [ih];rfl

theorem live_edge {e : Sym2 C.Live} (h : e ∈ (C.originalPath a).edges) :
    Sym2.map Subtype.val e ∈ C.route a := by
  rw [originalPath,same_edges] at h
  erw [← (C.path_spec a).2,List.mem_toFinset,← C.lift_back a,Walk.edges_map]
  exact List.mem_map.mpr ⟨e,h,rfl⟩

theorem original_disjoint (hm : 0 < C.m) :
    ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint
      (fun b => (C.originalPath b).edges.toFinset) := by
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Finset.disjoint_left.mp (C.disjoint_routes hm hb hc hbc)
    (C.live_edge b (List.mem_toFinset.mp he)) (C.live_edge c (List.mem_toFinset.mp hf))

end
end Unlayered.Product.Config
