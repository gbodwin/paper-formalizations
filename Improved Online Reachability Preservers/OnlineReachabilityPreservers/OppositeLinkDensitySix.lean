import OnlineReachabilityPreservers.OppositeLinkDepthThree
import OnlineReachabilityPreservers.HalfSixStartingLowerCaps
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Opposite-link density and a sufficient condition for half-six cleaning at the starting averages. -/

namespace OnlineReachabilityPreservers

open Finset Fintype

universe u

/-- If the three-step minimum-degree count would exceed the vertex budget,
successively deleting vertices of degree less than `d` bounds the edge count. -/
theorem simpleGraph_card_edges_of_depth_three_limit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (limit : Fintype.card V<d*(d-1)^2)
    (cycles : ∀ v (walk : G.Walk v v), walk.IsCycle → 6<walk.length) :
    G.edgeFinset.card≤(d-1)*Fintype.card V := by
  classical
  by_cases nonempty : Nonempty V
  · have existsLow : ∃ v, G.degree v<d := by
      by_contra! minimum
      exact limit.not_ge (@simpleGraph_card_ge_depth_three V _ nonempty G _ d minimum cycles)
    obtain ⟨v,small⟩ := existsLow
    let remain : Set V := {v}ᶜ
    let H := G.induce remain
    have count : Fintype.card ↥remain=Fintype.card V-1 := by
      change Fintype.card ↥({v}ᶜ : Set V)=_
      rw [← @card_unique ({v} : Set V),← card_compl_set]
    have positive : 0<Fintype.card V := Fintype.card_pos_iff.mpr nonempty
    have fewer : Fintype.card ↥remain<Fintype.card V := by omega
    have lift : H ↪g G := SimpleGraph.Embedding.induce remain
    have noShort : ∀ a (walk : H.Walk a a), walk.IsCycle → 6<walk.length := by
      intro a walk isCycle
      simpa only [SimpleGraph.Walk.length_map] using
        cycles (lift a) (walk.map lift.toHom) (isCycle.map lift.injective)
    have retained := simpleGraph_card_edges_of_depth_three_limit H d (fewer.trans limit) noShort
    have edgeCount : H.edgeFinset.card=G.edgeFinset.card-G.degree v := by
      simp only [H,remain,SimpleGraph.card_edgeFinset_induce_compl_singleton,SimpleGraph.card_edgeFinset_deleteIncidenceSet]
    calc
      _ ≤ H.edgeFinset.card+G.degree v := by rw [edgeCount]; omega
      _ ≤ (d-1)*(Fintype.card V-1)+(d-1) := Nat.add_le_add (by simpa only [count] using retained) (by omega)
      _ = _ := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤Fintype.card V)]
  · have emptyType : IsEmpty V := not_nonempty_iff.mp nonempty
    have empty : G=⊥ := by ext a b; exact (emptyType.false a).elim
    simp [empty]
termination_by Fintype.card V
decreasing_by exact fewer

local notation "Before" => SourceAudit.BeforeIn

/-- Under both bridge exclusions, a cubic bound on the vertex count bounds the number of opposite links. -/
theorem halfSixFullThree_oppositeLinkGraph_edges_le {V I : Type*} [Fintype V] [DecidableEq V] [LinearOrder I]
    {paths : I → List V} (three : BridgeFree (Before paths) 3) (six : HalfBridgeFree (Before paths) 6)
    (d : ℕ) (limit : Fintype.card V<d*(d-1)^2) :
    Nat.card (oppositeLinkGraph paths three).edgeSet≤(d-1)*Fintype.card V := by
  classical
  have bound := simpleGraph_card_edges_of_depth_three_limit (oppositeLinkGraph paths three) d limit
    (fun _ cycle simple => halfSixFullThree_oppositeLinkGraph_cycle_length_gt_six three six cycle simple)
  rwa [Nat.card_eq_fintype_card,(oppositeLinkGraph paths three).card_edgeSet]

private theorem halfSixFullThree_opposite_pruning_retained {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (three : BridgeFree (Before paths) 3) (six : HalfBridgeFree (Before paths) 6)
    (width : ℕ) (limit : n<(width+1)*width^2) (mass : 24*width*n≤11*(∑ i, (paths i).length)) :
    13*(∑ i, (paths i).length)≤24*(∑ i, (removeOppositeIntersections paths i).length) := by
  let E := Nat.card (oppositeLinkGraph paths three).edgeSet
  have edgeBound : E≤width*n := by
    simpa only [E,Fintype.card_fin,Nat.add_sub_cancel] using
      halfSixFullThree_oppositeLinkGraph_edges_le three six (width+1)
        (by simpa only [Fintype.card_fin,Nat.add_sub_cancel] using limit)
  have loss : (∑ i, (paths i).length)≤(∑ i, (removeOppositeIntersections paths i).length)+E :=
    removeOppositeIntersections_mass_with_link_count three simple
  have enough : 24*E≤11*(∑ i, (paths i).length) := by
    exact (Nat.mul_le_mul_left 24 edgeBound).trans (by simpa only [Nat.mul_assoc] using mass)
  omega

/-- When the stated vertex and mass bounds hold, half-six cleaning preserves both budgets and all starting-average caps. -/
theorem regularization_list_frozen_half_six_of_opposite_link_density {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (three : BridgeFree (Before paths) 3) (six : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (width : ℕ) (limit : n<(width+1)*width^2) (mass : 24*width*n≤11*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows :=
  regularization_list_frozen_half_six_after_opposite_pruning paths simple six three hn hp dense long
    (halfSixFullThree_opposite_pruning_retained paths simple three six width limit mass)

/-- The density condition also gives a distinct nonempty witness for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_six_of_opposite_link_density {n p : ℕ} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (three : BridgeFree (Before paths) 3) (six : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (width : ℕ) (limit : n<(width+1)*width^2) (mass : 24*width*n≤11*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows :=
  regularization_literal_frozen_half_six_after_opposite_pruning paths distinct valid six three hn hp dense
    (halfSixFullThree_opposite_pruning_retained paths (fun i => (valid i).2) three six width limit mass)

end OnlineReachabilityPreservers
