import Unlayered.PrunedGap
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config) (a : C.Demand)

theorem route_iff (e : Sym2 C.Live) :
    e ∈ (C.livePath a).edges ↔ Sym2.map Subtype.val e ∈ C.route a := by
  constructor
  · intro h
    exact C.live_edge a (by rw [originalPath,same_edges];exact h)
  · intro h
    erw [← (C.path_spec a).2,List.mem_toFinset,← C.lift_back a,Walk.edges_map] at h
    obtain ⟨f,hf,he⟩ := List.mem_map.mp h
    have hh : Sym2.map Subtype.val f = Sym2.map Subtype.val e := he
    exact (Sym2.map.injective Subtype.val_injective hh) ▸ hf

theorem pruned_partition :
    edges C.pruned = univ.biUnion (fun b => (C.livePath b).edges.toFinset) := by
  ext e
  have hh : e ∈ edges C.pruned ↔ Sym2.map Subtype.val e ∈ edges C.product := by
    induction e using Sym2.ind with
    | _ u v =>
      rw [edges,edges,mem_edgeFinset,mem_edgeFinset,Sym2.map_mk,mem_edgeSet,mem_edgeSet]
      rfl
  rw [hh,C.partition]
  simp only [mem_biUnion,List.mem_toFinset,C.route_iff]

theorem pruned_disjoint (hm : 0 < C.m) :
    ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint
      (fun b => (C.livePath b).edges.toFinset) := by
  have hh := C.original_disjoint hm
  simp only [originalPath,same_edges] at hh
  exact hh

theorem pruned_total (hm : 0 < C.m) :
    (edges C.pruned).card = ∑ b : C.Demand, (C.livePath b).length := by
  rw [C.pruned_count,C.total_edges hm]
  exact sum_congr rfl fun b _ => (C.original_length b).symm.trans
    (Walk.length_mapLe C.restored (C.livePath b))

end
end Unlayered.Product.Config
