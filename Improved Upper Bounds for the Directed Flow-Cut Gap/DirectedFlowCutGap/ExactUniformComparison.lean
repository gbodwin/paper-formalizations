import DirectedFlowCutGap.ExactUnitCostComparison
import DirectedFlowCutGap.UniformWeightReduction

/-! Exact gap comparisons for uniform weights (Theorems 28 and 4).
All parameters on the right are the size and mass of a single instance
class. No monotonicity of unit-cost gaps is required. -/
namespace DirectedFlowCutGap.ExactFlowCutGap
open scoped NNReal
noncomputable section

def UniformVertexBound (n : ℕ) (W : ℝ≥0) (k : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (H : Digraph U) (δ : ℝ≥0),
    Fintype.card U = n → totalWeight (fun _ : U => δ) = W →
    ∃ Y : Finset U, IsIntegralCut H Y (thresholdDemands H (fun _ => δ)) ∧
      (Y.card : ℝ≥0) ≤ (k : ℝ≥0) * totalWeight (fun _ : U => δ)

private theorem uniformBound_exists (n : ℕ) (W : ℝ≥0) :
    ∃ k, UniformVertexBound n W k := by
  refine ⟨vufg n W,?_⟩
  intro U _ _ H δ
  exact vufg_bound n W U H (fun _ => δ)

def vuufg (n : ℕ) (W : ℝ≥0) : ℕ := by
  classical
  exact Nat.find (uniformBound_exists n W)

theorem vuufg_bound (n : ℕ) (W : ℝ≥0) : UniformVertexBound n W (vuufg n W) := by
  classical
  exact Nat.find_spec (uniformBound_exists n W)

theorem vuufg_le {n : ℕ} {W : ℝ≥0} {k : ℕ} (bound : UniformVertexBound n W k) :
    vuufg n W ≤ k := by
  classical
  exact Nat.find_min' (uniformBound_exists n W) bound

theorem vufg_le_twice_of_uniform_bounds (n : ℕ) (W : ℝ≥0) (k : ℕ)
    (bounds : ∀ m ≤ 6*n, ∀ B ≤ 2*W, vuufg m B ≤ k) : vufg n W ≤ 2*k := by
  apply vufg_le
  intro V _ _ G w size mass
  have oracle : UniformWeightReduction.BoundedUniformRoundingOracle.{0}
      (6 * Fintype.card V) (2 * totalWeight w) k := by
    rw [size,mass]
    intro U _ _ H δ _ small budget
    obtain ⟨Y,valid,le⟩ := vuufg_bound _ _ U H δ rfl rfl
    exact ⟨Y,valid,le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (bounds _ small _ budget)) zero_le)⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    UniformWeightReduction.threshold_round_of_bounded_uniform_oracle G w k oracle

theorem theorem28 (n : ℕ) (W : ℝ≥0) :
    ∃ m ≤ 6*n, ∃ B ≤ 2*W, vufg n W ≤ 2 * vuufg m B := by
  by_contra! fail
  have positive := fail 0 (Nat.zero_le _) 0 zero_le
  have bounds : ∀ m ≤ 6*n, ∀ B ≤ 2*W, vuufg m B ≤ (vufg n W-1)/2 := by
    intro m size B budget
    have := fail m size B budget
    omega
  have := vufg_le_twice_of_uniform_bounds n W _ bounds
  omega

/-- The finite comparison underlying Theorem 4. -/
theorem theorem4_comparison (n : ℕ) (W : ℝ≥0) :
    ∃ m ≤ 24*n^2, ∃ B ≤ 6*W, vfg n W ≤ 12 * vuufg m B := by
  obtain ⟨k,dim,A,total,first⟩ := theorem29 n W
  obtain ⟨m,size,B,mass,second⟩ := theorem28 k A
  exact ⟨m,by omega,B,by linarith,by omega⟩

/-- Theorem 4 in the positive-slack convention for the subpolynomial
factor. The constant may depend on the slack but not on n or W. -/
theorem theorem4 (c : ℝ) (hc : 0 ≤ c)
    (uniform : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∀ B : ℝ≥0,
      (vuufg m B : ℝ) ≤ K * (m : ℝ)^δ * (B : ℝ)^c) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ W : ℝ≥0,
      (vfg n W : ℝ) ≤ C * (n : ℝ)^ε * (W : ℝ)^c := by
  intro ε hε
  obtain ⟨K,hK,bound⟩ := uniform (ε/2) (by positivity)
  refine ⟨12*K*(24:ℝ)^(ε/2)*6^c,by positivity,?_⟩
  intro n W
  obtain ⟨m,size,B,mass,comparison⟩ := theorem4_comparison n W
  have dim : (m:ℝ) ≤ 24 * (n:ℝ)^2 := by exact_mod_cast size
  have weight : (B:ℝ) ≤ 6 * (W:ℝ) := by exact_mod_cast mass
  have power : ((n:ℝ)^2)^(ε/2) = (n:ℝ)^ε := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
    rw [show 2 * (ε / 2) = ε by ring]
  calc
    _ ≤ 12 * (vuufg m B : ℝ) := by exact_mod_cast comparison
    _ ≤ 12 * (K * (m:ℝ)^(ε/2) * (B:ℝ)^c) := by gcongr; exact bound m B
    _ ≤ 12 * (K * (24*(n:ℝ)^2)^(ε/2) * (6*(W:ℝ))^c) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 24) (by positivity),
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) (by positivity),power]
      ring

end
end DirectedFlowCutGap.ExactFlowCutGap
