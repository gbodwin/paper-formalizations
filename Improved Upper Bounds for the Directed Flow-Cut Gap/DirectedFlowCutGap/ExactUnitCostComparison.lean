import DirectedFlowCutGap.WeakCutExactMarginal
import DirectedFlowCutGap.UnitCostReduction

/-! Theorem 29 of arXiv:2604.03412v3 with explicit constants. The two
arguments of the unit-cost gap are actual exact parameters chosen within
the stated bounds. No monotonicity in the total weight is needed. -/
namespace DirectedFlowCutGap.ExactFlowCutGap
open scoped NNReal
open UnitCostReduction
noncomputable section

/-- Unit cost at exactly n vertices and exactly total weight W. -/
def UnitVertexBound (n : ℕ) (W : ℝ≥0) (k : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (H : Digraph U) (z : U → ℝ≥0),
    Fintype.card U = n → totalWeight z = W →
    ∃ Y : Finset U, IsIntegralCut H Y (thresholdDemands H z) ∧
      (Y.card : ℝ≥0) ≤ (k : ℝ≥0) * totalWeight z

private theorem unitBound_exists (n : ℕ) (W : ℝ≥0) : ∃ k, UnitVertexBound n W k := by
  refine ⟨n,?_⟩
  intro U _ _ H z size _
  obtain ⟨Y,valid,price⟩ := (hasVertexRoundingFactor_card H z).round (fun _ => 1)
  rw [cutCost_unit,weightedCost_unit,size] at price
  exact ⟨Y,valid,NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul,NNReal.coe_natCast] using price)⟩

def vufg (n : ℕ) (W : ℝ≥0) : ℕ := by
  classical
  exact Nat.find (unitBound_exists n W)

theorem vufg_bound (n : ℕ) (W : ℝ≥0) : UnitVertexBound n W (vufg n W) := by
  classical
  exact Nat.find_spec (unitBound_exists n W)

theorem vufg_le {n : ℕ} {W : ℝ≥0} {k : ℕ} (bound : UnitVertexBound n W k) :
    vufg n W ≤ k := by
  classical
  exact Nat.find_min' (unitBound_exists n W) bound

/-- Only core vertices are contracted. The source and sink roles survive
even if the corresponding core has weight zero. -/
theorem vfg_le_six_of_unit_bounds (n : ℕ) (W : ℝ≥0) (k : ℕ)
    (bounds : ∀ m ≤ 4*n^2, ∀ B ≤ 3*W, vufg m B ≤ k) :
    vfg n W ≤ 6*k := by
  apply vfg_le
  intro G w total
  have oracle : BoundedUnitRoundingOracle.{0} (4*(Fintype.card (Fin n))^2)
      (3*totalWeight w) k := by
    rw [Fintype.card_fin,total]
    intro U _ _ H z size budget
    obtain ⟨Y,valid,le⟩ := vufg_bound _ _ U H z rfl rfl
    exact ⟨Y,valid,le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (bounds _ size _ budget)) zero_le)⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat,NNReal.coe_natCast] using
    hasVertexRoundingFactor_of_bounded_unit_oracle G w k oracle

/-- A witness for both big-O arguments in Theorem 29, without a unit-cost
oracle hypothesis. A bad comparison at every parameter would supply a
strictly smaller uniform integer bound, contradicting minimality. -/
theorem theorem29 (n : ℕ) (W : ℝ≥0) :
    ∃ m ≤ 4*n^2, ∃ B ≤ 3*W, vfg n W ≤ 6 * vufg m B := by
  by_contra! fail
  have positive := fail 0 (Nat.zero_le _) 0 zero_le
  have bounds : ∀ m ≤ 4*n^2, ∀ B ≤ 3*W, vufg m B ≤ (vfg n W-1)/6 := by
    intro m size B budget
    have := fail m size B budget
    omega
  have := vfg_le_six_of_unit_bounds n W _ bounds
  omega

end
end DirectedFlowCutGap.ExactFlowCutGap
