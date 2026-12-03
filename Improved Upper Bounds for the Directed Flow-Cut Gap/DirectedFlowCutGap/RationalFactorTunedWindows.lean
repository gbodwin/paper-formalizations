import DirectedFlowCutGap.RationalTunableEdgeFamily

/-! The factor-sensitive horizon permits finer weight precision. Each
exceptional factor threshold gets the precision allowed by its own power
of two, while the horizon remains near-linear at fixed multiplier. -/
namespace DirectedFlowCutGap.RationalTunableEdgeFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open ExactFlowCutGap (budgetScale criticalFactorBudget criticalFactorWindow efg)

private theorem scale_antitone {j k : Nat} (positive : 0 < j) (order : j ≤ k) :
    budgetScale k ≤ budgetScale j := by
  have expanded (a : Nat) (pos : 0 < a) : budgetScale a = 1+(a : ℝ≥0)⁻¹ := by
    have nonzero : (a : ℝ≥0) ≠ 0 := by exact_mod_cast pos.ne'
    unfold budgetScale
    field_simp
  rw [expanded k (positive.trans_le order),expanded j positive]
  have jPos : (0 : ℝ≥0) < (j : ℝ≥0) := by exact_mod_cast positive
  have jk : (j : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast order
  simpa only [add_comm] using add_le_add_left (inv_anti₀ jPos jk) (1 : ℝ≥0)

/-- When factor-scaled precision fails, the original total lies in a
window whose precision increases with the factor threshold. -/
theorem accelerated_exceptional_window {n multiplier : Nat} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) {W : ℝ≥0} (unit : 1 ≤ W)
    (exceptional : 2*efg n W < efg n (budgetScale (efg n W * multiplier) * W)) :
    ∃ level : Nat, 1 ≤ level ∧ level ≤ (n-1).log2 ∧
      W ∈ criticalFactorWindow n (2^(level-1)*multiplier) level := by
  let a := efg n W
  let level := a.log2+1
  let precision := a*multiplier
  let minimum := 2^a.log2*multiplier
  have active : 0 < a := ExactFlowCutGap.efg_pos_of_big_budget vertices unit
  obtain ⟨lower,upper⟩ := (Nat.log2_eq_iff active.ne').mp (show a.log2 = a.log2 from rfl)
  have high : 2^level ≤ efg n (budgetScale precision*W) := by
    change 2^(a.log2+1) ≤ _
    rw [pow_succ]
    exact (Nat.mul_le_mul_right 2 lower).trans (by
      change a * 2 ≤ efg n (budgetScale precision * W)
      rw [Nat.mul_comm a 2]
      exact exceptional.le)
  have index : level ≤ (n-1).log2 :=
    (Nat.le_log2 (by omega : n-1 ≠ 0)).mpr (high.trans (ExactFlowCutGap.efg_le_path_length n _))
  let feasible := {U : ℝ≥0 | 2^level ≤ efg n U}
  have present : budgetScale precision*W ∈ feasible := high
  have below : W ≤ criticalFactorBudget n level := by
    apply le_csInf (Set.nonempty_of_mem present)
    intro U belongs
    by_contra! tooLow
    exact (not_le_of_gt upper) ((show 2^level ≤ efg n U from belongs).trans
      (ExactFlowCutGap.efg_mono_weight (by omega) tooLow.le))
  have above : criticalFactorBudget n level ≤ budgetScale precision*W :=
    csInf_le (show BddBelow feasible from ⟨0,fun _ _ => bot_le⟩) present
  have minPos : 0 < minimum := Nat.mul_pos (pow_pos (by decide : 0 < (2 : Nat)) _) positive
  have minLe : minimum ≤ precision := Nat.mul_le_mul_right multiplier lower
  have expanded := above.trans (mul_le_mul_of_nonneg_right (scale_antitone minPos minLe)
    (show (0 : ℝ≥0) ≤ W from bot_le))
  have scalePos : 0 < budgetScale minimum := by
    unfold budgetScale
    have m : 0 < (minimum : ℝ≥0) := by exact_mod_cast minPos
    positivity
  refine ⟨level,Nat.succ_pos _,index,?_⟩
  change W ∈ criticalFactorWindow n minimum level
  exact ⟨(div_le_iff₀ scalePos).mpr (by rwa [mul_comm]),below⟩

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
