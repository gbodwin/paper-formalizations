import WideRate

namespace Better.Balls
universe u

/-- Theorem 4 with unit error multiplier and a single epsilon-dependent edge constant. -/
theorem unit_error {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℝ),
      1 ≤ E → E ≤ (Fintype.card V:ℝ)^(1/3:ℝ) →
      ∃ (J : SimpleGraph V) (d : ℕ), J ≤ G ∧
        (∀ x y, J.edist x y ≤ G.edist x y + d) ∧
        (J.edgeSet.ncard:ℝ) ≤ K*Fintype.card V*E ∧
        (d:ℝ) ≤ (Fintype.card V:ℝ)^(3/7+ε)/E^(9/7:ℝ) := by
  have h : 0 < ε/2 := by positivity
  obtain ⟨C,hc,sp⟩ := combined_real.{u} h
  let K := max C (C^(ε/2)⁻¹)
  have le : C ≤ K := le_max_left _ _
  refine ⟨K,hc.trans_le le,?_⟩
  intro V inst G E one hi
  let n := (Fintype.card V:ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  have ep : 0 < E := by linarith
  by_cases big : C ≤ n^(ε/2)
  · obtain ⟨J,d,sub,span,cost,err⟩ := sp G E one hi
    refine ⟨J,d,sub,span,cost.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le hn) ep.le),err.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_right big (Real.rpow_nonneg hn _)).trans
    rw [← Real.rpow_add_of_nonneg hn h.le (by positivity),show ε/2+(3/7+ε/2)=3/7+ε by ring]
  have small : n ≤ K := by
    apply le_trans _ (le_max_right _ _)
    have b := Real.rpow_le_rpow (Real.rpow_nonneg hn _) (le_of_not_ge big) (inv_nonneg.mpr h.le)
    rwa [← Real.rpow_mul hn,mul_inv_cancel₀ h.ne',Real.rpow_one] at b
  refine ⟨G,0,le_rfl,by simp,?_,by simp only [Nat.cast_zero]; positivity⟩
  have cost : (G.edgeSet.ncard:ℝ) ≤ n^2 := by unfold n;exact_mod_cast edge_limit G
  rw [sq] at cost
  exact cost.trans ((mul_le_mul_of_nonneg_right small hn).trans
    (le_mul_of_one_le_right (mul_nonneg (hc.le.trans le) hn) one))

theorem beta_zero {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      ∃ (J : SimpleGraph V) (d : ℕ), J ≤ G ∧
        (∀ x y, J.edist x y ≤ G.edist x y + d) ∧
        (J.edgeSet.ncard:ℝ) ≤ K*Fintype.card V ∧
        (d:ℝ) ≤ (Fintype.card V:ℝ)^(3/7+ε) := by
  obtain ⟨K,hk,sp⟩ := unit_error.{u} pos
  refine ⟨K,hk,?_⟩
  intro V inst G
  by_cases h : 0 < Fintype.card V
  · simpa using sp G 1 le_rfl (Real.one_le_rpow (by exact_mod_cast h) (by norm_num))
  have cost := edge_limit G
  rw [Nat.eq_zero_of_not_pos h] at cost
  have eq : G.edgeSet.ncard = 0 := by simpa using cost
  exact ⟨G,0,le_rfl,by simp,by rw [eq];simp;positivity,by simp only [Nat.cast_zero];positivity⟩
end Better.Balls
