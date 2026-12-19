import DirectedFlowCutGap.ExactEdgeVertexComparison

/-! The two headline bounds in the exact least-integer convention.
The same constant works for both models, including totals below one. -/
namespace DirectedFlowCutGap.ExactFlowCutGap
open scoped NNReal
noncomputable section

/-- Round a real coefficient up only where both the dimension and the
scale are large enough to absorb the integer rounding error. -/
private theorem exact_edge_bound {n : ℕ} {W : ℝ≥0} {K s : ℝ} (hk : 0 < K) (hs : 0 ≤ s)
    (large : 1 ≤ (n:ℝ) → 1 ≤ (W:ℝ) → 1 ≤ s)
    (bound : ∀ (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0), totalEdgeWeight G w = W →
      HasEdgeRoundingFactor G w (K*s)) :
    (efg n W : ℝ) ≤ (K+1) * s := by
  by_cases pos : 1 ≤ n
  · by_cases big : 1 ≤ W
    · have one := large (by exact_mod_cast pos) (by exact_mod_cast big)
      have rounded : efg n W ≤ ⌈K*s⌉₊ := by
        apply efg_le
        intro G w h
        exact WeakDecomposition.edge_factor_mono (bound G w h) (Nat.le_ceil _)
      have ceiling := Nat.ceil_lt_add_one (mul_nonneg hk.le hs)
      exact (Nat.cast_le.mpr rounded).trans (by linarith)
    · rw [efg_zero_of_small_budget (lt_of_not_ge big),Nat.cast_zero]
      positivity
  · rw [efg_zero_of_card_le_one (by omega),Nat.cast_zero]
    positivity

theorem exact_edge_main (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ W : ℝ≥0,
      (efg n W : ℝ) ≤ K * (n:ℝ)^(1/3+ε) ∧
      (efg n W : ℝ) ≤ K * (n:ℝ)^ε * (W:ℝ)^(1/2:ℝ) := by
  obtain ⟨A,ha,size⟩ := AdaptiveEdgeBound.hasEdgeRoundingFactor_uniform.{0} ε he
  obtain ⟨B,hb,mass⟩ := AdaptiveEdgeBound.hasEdgeWeightRoundingFactor_uniform.{0} ε he
  refine ⟨max (A+1) (B+1),by positivity,fun n W => ⟨?_,?_⟩⟩
  · refine le_trans (exact_edge_bound ha (by positivity) ?_ ?_)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact fun hn _ => Real.one_le_rpow hn (by positivity)
    · intro G w _
      simpa only [Fintype.card_fin] using size (Fin n) G w
  · rw [mul_assoc]
    refine le_trans (exact_edge_bound hb (by positivity) ?_ ?_)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · intro hn hw
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn he.le)
        (Real.one_le_rpow hw (by norm_num))
    · intro G w total
      simpa only [Fintype.card_fin,total,mul_assoc] using mass (Fin n) G w

/-- Theorem 1 and Theorem 2 at once. One constant, independent of the
vertex count and total mass, bounds the larger of the two integer gaps
by the smaller of the two scales. -/
theorem main_gaps (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ W : ℝ≥0,
      (↑(max (vfg n W) (efg n W)) : ℝ) ≤
        C * min ((n:ℝ)^(1/3+ε)) ((n:ℝ)^ε * (W:ℝ)^(1/2:ℝ)) := by
  obtain ⟨K,hk,bound⟩ := exact_edge_main ε he
  refine ⟨K*(2:ℝ)^(1/3+ε),by positivity,fun n W => ?_⟩
  have le : max (vfg n W) (efg n W) ≤ efg (2*n) W :=
    max_le (theorem31 n W) (efg_mono_vertex_count (by omega) W)
  obtain ⟨size,mass⟩ := bound (2*n) W
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at size mass
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_trans (Nat.cast_le.mpr le)
  refine le_min (by simpa only [mul_assoc] using size) ?_
  have mono : (2:ℝ)^ε ≤ 2^(1/3+ε) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  apply mass.trans
  simp only [mul_assoc]
  gcongr

end
end DirectedFlowCutGap.ExactFlowCutGap
