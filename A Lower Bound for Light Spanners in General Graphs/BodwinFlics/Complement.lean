import BodwinFlics.Pruning
/-! §2.3. Choose the orientation of an arbitrary specified edge of a cycle.
The complementary walk uses precisely the multiset of other edges. -/

namespace BodwinFlics
open SimpleGraph LightSpanners
variable {V : Type*} {G : SimpleGraph V} {a u v : V}

theorem directed_complement (p : G.Walk a a) (he : s(u,v) ∈ p.edges) :
    ∃ q : G.Walk v u, (s(u,v) :: q.edges).Perm p.edges := by
  obtain ⟨x,y,h,l,r,hxy,rfl⟩ := split_at_edge p he
  have hr : (s(x,y) :: (r.append l).edges).Perm (l.append (.cons h r)).edges := by
    rw [Walk.edges_append,Walk.edges_append,Walk.edges_cons]
    exact List.perm_append_comm.cons _ |>.trans List.perm_middle.symm
  rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨r.append l,hr⟩
  · refine ⟨(r.append l).reverse,?_⟩
    rw [Sym2.eq_swap, Walk.edges_reverse]
    exact (List.reverse_perm _).cons _ |>.trans hr

theorem weight_complement (p : G.Walk a a) (q : G.Walk v u)
    (hp : (s(u,v) :: q.edges).Perm p.edges) (w : Sym2 V → ℝ) :
    w s(u,v) + walkWeight w q = walkWeight w p := by
  simpa only [walkWeight,List.map_cons,List.sum_cons] using (hp.map w).sum_eq

end BodwinFlics
