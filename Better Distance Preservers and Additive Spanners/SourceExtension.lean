import Rooted
namespace Better.Rooted
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s : V}

theorem routed (π : Scheme G) (le : H ≤ G) (eq : H.edgeSet = overlay π (demands s))
    (x : V) : ∃ q : H.Path s x, q.val.length = (π (s,x)).n ∧
      ∀ i ≤ (π (s,x)).n, q.val.getVert i = (π (s,x)).w.atV i := by
  let r := π (s,x)
  let w : Walk (arcs H) s x r.n := ⟨r.w.atV,r.w.first,r.w.last,fun i hi =>
    mem_arcs.mpr (H.mem_edgeSet.mp (eq.symm ▸
      (show s(r.w.atV i,r.w.atV (i+1)) ∈ overlay π (demands s) from
        ⟨(s,x),by simp,i,hi,rfl⟩)))⟩
  obtain ⟨u,len,h⟩ := Fidelity.bridge w
  have reach : H.Reachable s x := ⟨u⟩
  obtain ⟨v,hv⟩ := reach.exists_walk_length_eq_edist
  have best : (u.length:ℕ∞) ≤ H.edist s x := by
    rw [len,← hv]
    exact ENat.natCast_le_natCast.mpr (r.sh (m := v.length)
      ⟨v.getVert,v.getVert_zero,v.getVert_length,fun _ i => mem_arcs.mpr (le (v.adj_getVert_succ i))⟩)
  exact ⟨⟨u,u.isPath_of_length_eq_dist (ENat.natCast_inj.mp
    ((le_antisymm best u.edist_le).trans reach.coe_dist_eq_edist.symm))⟩,len,h⟩

/-- The source paths of any tree overlay can themselves be retained.
The globally consistent extension may change unrelated paths. -/
theorem extend (π : Scheme G) (eq : H.edgeSet = overlay π (demands s)) (tree : H.IsTree) :
    ∃ ρ : Scheme G, Consistent ρ ∧ H.edgeSet = overlay ρ (demands s) ∧
      ∀ x, (π (s,x)).n = (ρ (s,x)).n ∧
        ∀ i ≤ (π (s,x)).n, (π (s,x)).w.atV i = (ρ (s,x)).w.atV i := by
  obtain ⟨J,le,je,j,dist⟩ := source_overlay π s
  have same := SimpleGraph.edgeSet_injective (je.trans eq.symm)
  subst J
  have conn : ∀ x y, G.Reachable x y := fun x y => (j.preconnected x y).mono le
  obtain ⟨ρ,c,hit⟩ := (bfs_iff conn s).mp ⟨le,tree,dist⟩
  refine ⟨ρ,c,hit,?_⟩
  intro x
  obtain ⟨u,lu,hu⟩ := routed π le eq x
  obtain ⟨v,lv,hv⟩ := routed ρ le hit x
  have e := (tree.isAcyclic.subsingleton_path _ _).elim u v
  subst v
  have len := lu.symm.trans lv
  exact ⟨len,fun i hi => (hu i hi).symm.trans (hv i (hi.trans len.le))⟩
end Better.Rooted
