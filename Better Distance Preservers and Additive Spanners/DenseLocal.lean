import Coefficient

namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V]

/-- Radius-one trees at low vertices and full trees at disjoint high centers. -/
theorem dense_local (G : SimpleGraph V) {e : ℕ} (he : 0 < e)
    (high : Fintype.card V ≤ e^2) :
    ∃ J : SimpleGraph V, Spans G J 4 ∧ J.edgeSet.ncard ≤ 2*e*Fintype.card V := by
  classical
  let n := Fintype.card V
  let A := univ.filter (fun x => (ball G x 1).card ≤ e)
  let B := univ.filter (fun x => e < (ball G x 1).card)
  obtain ⟨S,sub,disj,cov⟩ := greedy G (fun _ => 1) B
  have few : S.card ≤ e := by
    have p := card_le_univ (S.biUnion fun x => ball G x 1)
    rw [card_biUnion disj] at p
    apply Nat.le_of_mul_le_mul_right _ he
    calc
      _ = ∑ _x ∈ S, e := by simp
      _ ≤ _ := (sum_le_sum (fun x hx => (mem_filter.mp (sub hx)).2.le)).trans (p.trans high)
        |>.trans (le_of_eq (sq e))
  choose L ll lc ld using fun v => tree G v 1
  choose R rl rc rd using fun v => tree G v n
  let J := (⨆ v ∈ A, L v) ⊔ (⨆ v ∈ S, R v)
  refine ⟨J,⟨sup_le (iSup₂_le (fun v _ => ll v)) (iSup₂_le (fun v _ => rl v)),?_⟩,?_⟩
  · intro x y
    by_cases conn : G.Reachable x y
    case neg => rw [SimpleGraph.edist_eq_top_of_not_reachable conn,top_add];exact le_top
    obtain ⟨p,h⟩ := conn.exists_walk_length_eq_edist
    obtain ⟨w⟩ := walk_of_edist h.symm
    by_cases hit : ∃ i ≤ p.length, w.atV i ∈ B
    · obtain ⟨i,hi,bi⟩ := hit
      obtain ⟨c,hc,near⟩ := cov _ bi
      have le : R c ≤ J := le_sup_of_le_right (le_iSup₂_of_le c hc le_rfl)
      have left := segment_distance h.symm w (Nat.zero_le i) hi
      rw [w.first,Nat.sub_zero,SimpleGraph.edist_comm] at left
      have right := segment_distance h.symm w hi le_rfl
      rw [w.last] at right
      have close (z : V) (k : ℕ) (a : G.edist (w.atV i) z = k) :
          J.edist c z ≤ ↑(2+k) := by
        have ub := combine (in_ball.mp near) a.le (k := 2+k) (by omega)
        have mem : z ∈ ball G c n := in_ball.mpr (component_bound
          (SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ub)))
        exact (SimpleGraph.edist_anti le).trans ((rd c z mem).le.trans ub)
      have front := close x _ left
      rw [SimpleGraph.edist_comm] at front
      rw [← h,← Nat.cast_add]
      exact combine front (close y _ right) (by omega)
    have toVertex (i : ℕ) (hi : i ≤ p.length) : J.edist x (w.atV i) ≤ i := by
      induction i with
      | zero => simp [w.first]
      | succ i ih =>
        have small : w.atV i ∈ A := mem_filter.mpr ⟨mem_univ _,le_of_not_gt
          (fun big => hit ⟨i,by omega,mem_filter.mpr ⟨mem_univ _,big⟩⟩)⟩
        have le : L (w.atV i) ≤ J := le_sup_of_le_left (le_iSup₂_of_le _ small le_rfl)
        have step : G.edist (w.atV i) (w.atV (i+1)) = ↑(1:ℕ) := by
          simpa using SimpleGraph.edist_eq_one_iff_adj.mpr (mem_arcs.mp (w.step i hi))
        exact combine (ih (by omega)) ((SimpleGraph.edist_anti le).trans
          ((ld _ _ (in_ball.mpr step.le)).le.trans step.le)) le_rfl
    have done := toVertex p.length le_rfl
    rw [w.last,h] at done
    exact done.trans le_self_add
  · have lc' : (⨆ v ∈ A, L v).edgeSet.ncard ≤ n*e := by
      apply (union_bound A L).trans
      apply (sum_le_sum (fun v hv => (lc v).trans (mem_filter.mp hv).2)).trans
      simpa using Nat.mul_le_mul_right e (card_le_univ A)
    have rc' : (⨆ v ∈ S, R v).edgeSet.ncard ≤ e*n := by
      apply (union_bound S R).trans
      apply (sum_le_sum (fun v _ => (rc v).trans (card_le_univ _))).trans
      simpa using Nat.mul_le_mul_right n few
    unfold J
    rw [SimpleGraph.edgeSet_sup]
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add lc' rc').trans
      (by unfold n;ring_nf;exact le_rfl))
end Better.Balls
