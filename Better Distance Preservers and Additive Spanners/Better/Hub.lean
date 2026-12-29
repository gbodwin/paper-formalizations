import Better.Extension

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- One of the shortest routes may pass through z. No prior route
selection needs to pass through it. -/
def Via (G : SimpleGraph V) (z x y : V) : Prop :=
  G.edist x z + G.edist z y = G.edist x y

theorem hub_trees (G : SimpleGraph V) (S : Finset V) :
    ∃ T ≤ G, T.edgeSet.ncard ≤ S.card * Fintype.card V ∧
      ∀ z ∈ S, ∀ x y, Via G z x y → T.edist x y = G.edist x y := by
  classical
  let m := Fintype.card V
  choose F sub cnt eq using fun z : V => tree G z m
  let T := ⨆ z ∈ S, F z
  have le : T ≤ G := iSup₂_le fun z _ => sub z
  refine ⟨T,le,(union_bound S F).trans ?_,?_⟩
  · calc
      _ ≤ ∑ _z ∈ S, m := sum_le_sum fun z _ => (cnt z).trans (card_le_univ _)
      _ = _ := by simp [m]
  intro z hz x y via
  have incl : F z ≤ T := le_iSup₂_of_le z hz le_rfl
  have stay (u : V) : T.edist z u = G.edist z u := by
    refine le_antisymm ?_ (SimpleGraph.edist_anti le)
    by_cases reach : G.Reachable z u
    · exact (SimpleGraph.edist_anti incl).trans (eq z u (in_ball.mpr (component_bound reach))).le
    rw [SimpleGraph.edist_eq_top_of_not_reachable reach]
    exact le_top
  refine le_antisymm ((T.edist_triangle (v := z)).trans ?_) (SimpleGraph.edist_anti le)
  rw [SimpleGraph.edist_comm,stay,stay,SimpleGraph.edist_comm (u := z) (v := x)]
  exact via.le

/-- Reserve at most E shortest-path trees and use at most E disjoint
batches of requests on the remaining pairs. Overlapping edges pay once. -/
theorem hub_residual (G : SimpleGraph V) (P R : Finset (V × V)) (S : Finset V)
    (E : ℕ) (hubs : S.card ≤ E) (few : R.card^2 ≤ Fintype.card V*E^2)
    (hit : ∀ q ∈ P, q ∉ R → ∃ z ∈ S, Via G z q.1 q.2) :
    ∃ H ≤ G, (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      H.edgeSet.ncard ≤ 6*E*Fintype.card V := by
  classical
  let m := Fintype.card V
  let d := m.sqrt+1
  have sm : R.card ≤ d*E := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact few.trans (Nat.mul_le_mul_right _ (Nat.lt_succ_sqrt' m).le)
  obtain ⟨T,le,ct,paid⟩ := hub_trees G S
  obtain ⟨J,lj,kept,cj⟩ := partition_pairs G R d E sm
  have sub : T ⊔ J ≤ G := sup_le le lj
  refine ⟨_,sub,?_,?_⟩
  · intro q hp
    refine le_antisymm ?_ (SimpleGraph.edist_anti sub)
    by_cases h : q ∈ R
    · exact (SimpleGraph.edist_anti le_sup_right).trans (kept q h).le
    obtain ⟨z,hz,v⟩ := hit q hp h
    exact (SimpleGraph.edist_anti le_sup_left).trans (paid z hz _ _ v).le
  by_cases pos : 0 < m
  · have l : d^2 ≤ 4*m := by
      have sq := Nat.sqrt_le m
      unfold d
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m.sqrt]
    rw [SimpleGraph.edgeSet_sup]
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add
      (ct.trans (Nat.mul_le_mul_right _ hubs))
      (cj.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left l m)))).trans
        (by unfold m; ring_nf; exact le_rfl))
  have zero : Fintype.card V = 0 := Nat.eq_zero_of_not_pos pos
  exact (edge_limit _).trans (by simp [zero])
end Better.Balls
