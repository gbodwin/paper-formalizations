import Better.Segments
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {c x : V} {r n : ℕ}

theorem predecessor (h : G.edist c x = ↑(n+1)) :
    ∃ y, G.Adj y x ∧ G.edist c y = n := by
  obtain ⟨w⟩ := walk_of_edist h
  have e := mem_arcs.mp (w.step n (by omega))
  rw [w.last] at e
  have d := segment_distance h w (Nat.zero_le n) (by omega)
  rw [w.first,Nat.sub_zero] at d
  exact ⟨_,e,d⟩

/-- A shortest-path tree inside a closed ball, as a spanning subgraph
with isolated vertices off the ball. -/
theorem tree (G : SimpleGraph V) (c : V) (r : ℕ) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.edgeSet.ncard ≤ (ball G c r).card ∧
      ∀ x ∈ ball G c r, T.edist c x = G.edist c x := by
  classical
  have ex (x : V) : ∃ u, ∀ n : ℕ, G.edist c x = ↑(n+1) →
      G.Adj u x ∧ G.edist c u = n := by
    by_cases h : ∃ n : ℕ, G.edist c x = ↑(n+1)
    · obtain ⟨n,hn⟩ := h
      obtain ⟨u,adj,d⟩ := predecessor hn
      refine ⟨u,fun m hm => ?_⟩
      have eq : n+1 = m+1 := by exact_mod_cast hn.symm.trans hm
      rw [show m = n by omega]
      exact ⟨adj,d⟩
    exact ⟨c,fun n hn => False.elim (h ⟨n,hn⟩)⟩
  choose par spec using ex
  let E := (fun x => s(par x,x)) '' (ball G c r : Set V)
  let T := G ⊓ SimpleGraph.fromEdgeSet E
  have sub : T ≤ G := inf_le_left
  have bound : T.edgeSet.ncard ≤ (ball G c r).card := by
    have le : T.edgeSet ⊆ E := by
      apply Set.Subset.trans (SimpleGraph.edgeSet_mono (show T ≤ SimpleGraph.fromEdgeSet E from inf_le_right))
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    apply le_trans (Set.ncard_le_ncard le)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_image_le
  have go (n : ℕ) (x : V) (eq : G.edist c x = n) (le : n ≤ r) :
      T.edist c x ≤ n := by
    induction n generalizing x with
    | zero =>
      have cx : c = x := (SimpleGraph.edist_eq_zero_iff (G := G)).mp (by simpa using eq)
      simp [cx]
    | succ n ih =>
      obtain ⟨e,dist⟩ := spec x n eq
      have adj : T.Adj (par x) x := by
        refine ⟨e,(SimpleGraph.fromEdgeSet_adj E).mpr ⟨?_,e.ne⟩⟩
        exact ⟨x,in_ball.mpr (eq.le.trans (ENat.natCast_le_natCast.mpr le)),rfl⟩
      have step : T.edist (par x) x ≤ ↑(1:ℕ) := by
        simp [SimpleGraph.edist_eq_one_iff_adj.mpr adj]
      exact combine (ih _ dist (by omega)) step le_rfl
  refine ⟨T,sub,bound,?_⟩
  intro x hx
  obtain ⟨n,eq,le⟩ := ENat.le_natCast_iff.mp (in_ball.mp hx)
  exact le_antisymm ((go n x eq le).trans eq.ge) (SimpleGraph.edist_anti sub)

omit [Fintype V] in
theorem map_dist {W : Type*} {K : SimpleGraph W} (f : K →g H) (u v : W) :
    H.edist (f u) (f v) ≤ K.edist u v := by
  by_cases h : K.Reachable u v
  · obtain ⟨w,e⟩ := h.exists_walk_length_eq_edist
    have a := (w.map f).edist_le
    rw [SimpleGraph.Walk.length_map,e] at a
    exact a
  rw [SimpleGraph.edist_eq_top_of_not_reachable h]
  exact le_top

theorem lift_graph (G : SimpleGraph V) (S : Finset V) {K : SimpleGraph ↥S}
    (le : K ≤ G.induce (S : Set V)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard ≤ K.edgeSet.ncard ∧
      ∀ u v : ↥S, H.edist u.val v.val ≤ K.edist u v := by
  let f : ↥S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let H := K.map f
  have sub : H ≤ G := SimpleGraph.map_le_iff_le_comap.mpr le
  have count := SimpleGraph.edgeSet_map f K
  let hom : K →g H := ⟨f,fun {u v} h =>
    (SimpleGraph.map_adj f K _ _).mpr ⟨u,v,h,rfl,rfl⟩⟩
  refine ⟨H,sub,?_,map_dist hom⟩
  unfold H
  rw [count]
  exact Set.ncard_image_le

omit [Fintype V] in
theorem union_bound {I : Type*} (s : Finset I) (F : I → SimpleGraph V) :
    (⨆ i ∈ s, F i).edgeSet.ncard ≤ ∑ i ∈ s, (F i).edgeSet.ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.iSup_insert,SimpleGraph.edgeSet_sup,sum_insert hi]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
end Better.Balls
