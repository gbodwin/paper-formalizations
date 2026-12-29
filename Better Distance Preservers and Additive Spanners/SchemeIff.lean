import BatchRepair

namespace Better
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- The preserver characterization even when demands may have infinite distance. -/
theorem paths_iff (le : H ≤ G) (P : Finset (V × V)) :
    (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ↔
    ∀ p ∈ P, G.Reachable p.1 p.2 → Nonempty (Route (arcs G) (arcs H) p) := by
  constructor
  · intro h p hp r
    obtain ⟨w,hw⟩ := r.exists_walk_length_eq_edist
    obtain ⟨v⟩ := Balls.walk_of_edist ((h p hp).trans hw.symm)
    refine ⟨⟨w.length,v,?_⟩⟩
    intro n u
    apply ENat.natCast_le_natCast.mp
    rw [hw]
    exact walk_bound (fun _ _ e => mem_arcs.mp e) u
  intro h p hp
  refine le_antisymm ?_ (SimpleGraph.edist_anti le)
  by_cases r : G.Reachable p.1 p.2
  · obtain ⟨w,hw⟩ := r.exists_walk_length_eq_edist
    obtain ⟨v⟩ := h p hp r
    apply (walk_bound (H := H) (fun _ _ e => mem_arcs.mp e) v.w).trans
    rw [← hw]
    obtain ⟨u⟩ := Balls.walk_of_edist hw.symm
    exact ENat.natCast_le_natCast.mpr (v.sh u)
  rw [SimpleGraph.edist_eq_top_of_not_reachable r]
  exact le_top

/-- Lines 212–215. A preserver may contain extra edges. -/
theorem scheme_iff (le : H ≤ G) (connected : ∀ x y, G.Reachable x y) (P : Finset (V × V)) :
    (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ↔
    ∃ π : Scheme G, overlay π P ⊆ H.edgeSet := by
  classical
  rw [paths_iff le]
  constructor
  · intro h
    obtain ⟨ρ,_⟩ := Ties.consistent_scheme G connected le_rfl
    have sub : arcs H ⊆ arcs G := by
      rintro ⟨x,y⟩ e
      exact mem_arcs.mpr (le (mem_arcs.mp e))
    have ex (p : V × V) : ∃ w : Route (arcs G) (arcs G) p, p ∈ P →
        ∀ i < w.n, H.Adj (w.w.atV i) (w.w.atV (i+1)) := by
      by_cases hp : p ∈ P
      · obtain ⟨v⟩ := h p hp (connected _ _)
        exact ⟨⟨v.n,v.w.mono sub,v.sh⟩,fun _ i hi => mem_arcs.mp (v.w.step i hi)⟩
      exact ⟨ρ p,fun e => (hp e).elim⟩
    choose π spec using ex
    refine ⟨π,?_⟩
    rintro _ ⟨p,hp,i,hi,rfl⟩
    exact H.mem_edgeSet.mpr (spec p hp i hi)
  rintro ⟨π,sub⟩ p hp _
  let w := (π p).w
  exact ⟨⟨(π p).n,⟨w.atV,w.first,w.last,fun i hi =>
    mem_arcs.mpr (H.mem_edgeSet.mp (sub ⟨p,hp,i,hi,rfl⟩))⟩,(π p).sh⟩⟩
end Better
