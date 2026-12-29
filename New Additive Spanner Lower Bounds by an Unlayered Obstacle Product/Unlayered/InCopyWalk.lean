import Unlayered.Bridge
namespace Unlayered.Product.Config
open SimpleGraph Grid Finset
open scoped Classical
noncomputable section
variable (C : Config) {u v w : C.Node} {A B : List (Sym2 C.Node)}

def InCopyWalk (u v : C.Node) (L : List (Sym2 C.Node)) :=
  ∃ (o : C.O) (s t : C.I) (p : C.innerGraph.Walk s t), u = C.inside o s ∧
    v = C.inside o t ∧ L = p.edges.map (Sym2.map (C.inside o))

theorem inCopy_nil (h : C.Core u) : C.InCopyWalk u u [] := by
  obtain ⟨o,s,rfl⟩ := h
  exact ⟨o,s,s,.nil,rfl,rfl,rfl⟩

theorem inCopy_append (h : C.InCopyWalk u v A) (h' : C.InCopyWalk v w B) :
    C.InCopyWalk u w (A++B) := by
  obtain ⟨o,s,t,p,rfl,rfl,rfl⟩ := h
  obtain ⟨o',t',z,q,he,rfl,rfl⟩ := h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
  exact ⟨_,_,_,p.append q,rfl,rfl,by rw [Walk.edges_append,List.map_append]⟩

theorem inCopy_one {a : C.Demand} {i : ℕ} (h : s(u,v) ∈ C.block a i) :
    C.InCopyWalk u v [s(u,v)] := by
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have e := step_adj C.hi (C.label a) (mem_range.mp hj)
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,.cons e .nil,rfl,rfl,rfl⟩
  · exact ⟨_,_,_,.cons e.symm .nil,rfl,rfl,rfl⟩

theorem inCopy_length {o o' : C.O} {s t : C.I}
    (h : C.InCopyWalk (C.inside o s) (C.inside o' t) A) :
    o = o' ∧ ∃ p : C.innerGraph.Walk s t, A.length = p.length := by
  obtain ⟨_,_,_,p,he,hf,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj hf)
  exact ⟨rfl,p,by rw [List.length_map,Walk.length_edges]⟩
end
end Unlayered.Product.Config
