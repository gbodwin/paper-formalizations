import DirectedFlowCutGap.RationalTunableEdgeFamily

/-! The factor-sensitive horizon permits finer weight precision. Each
exceptional factor threshold gets the precision allowed by its own power
of two, while the horizon remains near-linear at fixed multiplier. -/
namespace DirectedFlowCutGap.RationalTunableEdgeFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open ExactFlowCutGap (budgetScale criticalFactorWindow efg)

/-- When factor-scaled precision fails, the original total lies in a
window whose precision increases with the factor threshold. -/
theorem accelerated_exceptional_window {n multiplier : Nat} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) {W : ℝ≥0} (unit : 1 ≤ W)
    (exceptional : 2*efg n W < efg n (budgetScale (efg n W * multiplier) * W)) :
    ∃ level : Nat, 1 ≤ level ∧ level ≤ (n-1).log2 ∧
      W ∈ criticalFactorWindow n (2^(level-1)*multiplier) level :=
  ExactFlowCutGap.factor_scaled_exceptional_window vertices positive unit exceptional

/-- Outside the narrower threshold windows, the actual transformed-budget
family has the factor-tuned horizon at the original factor up to 16. -/
theorem factorTunedFamily_or_narrow_window {n multiplier : Nat} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ totalEdgeWeight (graph A) (weights w)) :
    let W := totalEdgeWeight (graph A) (weights w)
    let original := efg n W
    let k := original*multiplier
    let after := efg n (totalEdgeWeight (graph A) (weights (processed k w)))
    let cuts := (factorTunedFamily k A w (max original after)).cuts
    (∃ level : Nat, 1 ≤ level ∧ level ≤ (n-1).log2 ∧ W ∈ criticalFactorWindow n (2^(level-1)*multiplier) level) ∨
      (0 < cuts.length ∧
        cuts.length ≤ 2*(n*multiplier)*
          (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
        (∀ X ∈ cuts, Good A w X) ∧ ∀ e,
          (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(cuts.length : ℝ) ≤
            16*(originalWeight A w e : ℝ)*(efg n W : ℝ)) := by
  let W := totalEdgeWeight (graph A) (weights w)
  let k := efg n W*multiplier
  let V := totalEdgeWeight (graph A) (weights (processed k w))
  by_cases stable : efg n V ≤ 2*efg n W
  · exact Or.inr (factorTunedFamily_original vertices positive A w unit stable)
  · have budget : V ≤ budgetScale k*W := by
      dsimp only [V,W]
      rw [processed_value]
      exact ExactFlowCutGap.budgetReweight_total k (graph A) (weights w)
    have fails := (lt_of_not_ge stable).trans_le (ExactFlowCutGap.efg_mono_weight (by omega) budget)
    exact Or.inl (accelerated_exceptional_window vertices positive unit fails)

end DirectedFlowCutGap.RationalTunableEdgeFamily
