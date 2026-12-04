import DirectedFlowCutGap.RationalBoundedWalkWeights
import DirectedFlowCutGap.RationalOriginalEdgeFamily

/-! A weighted walk certificate for removing light arcs while spending only
the original weight budget. It checks accumulated removed weight directly. -/

namespace DirectedFlowCutGap.RationalWeightedLightBudget

open scoped NNReal NNRat ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal)
open RationalOriginalEdgeFamily (floor)
open WeakDecomposition
open ExactFlowCutGap

variable {n : ℕ}

private def cap (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) : ℚ≥0 :=
  min 1 (originalWeight A w e)

private def cappedTotal (A : Adjacency n) (w : Weights n) : ℚ≥0 :=
  ∑ e, cap A w e

/-- Amount of original clipped edge length discarded at the given cutoff. -/
def removed (A : Adjacency n) (w : Weights n) (d : ℚ≥0) (e : Fin n × Fin n) : ℚ≥0 :=
  if cap A w e ≤ d then cap A w e else 0

private def removedTotal (A : Adjacency n) (w : Weights n) (d : ℚ≥0) : ℚ≥0 :=
  ∑ e, removed A w d e

private def retainedTotal (A : Adjacency n) (w : Weights n) (d : ℚ≥0) : ℚ≥0 :=
  cappedTotal A w - removedTotal A w d

/-- The budget available for path loss is the fraction of the original total
freed by clipping and deletion, capped at one quarter. -/
def lossBudget (A : Adjacency n) (w : Weights n) (d : ℚ≥0) : ℚ≥0 :=
  min (1/4) ((originalTotal A w - retainedTotal A w d) / originalTotal A w)

private def targets (D : List (Fin n × Fin n)) (s : Fin n) : List (Fin n) :=
  D.filterMap fun (u,v) => if u = s then some v else none

/-- Check every original demand endpoint at all walk lengths below the
vertex count, using exact rational removed weights. -/
def accepts (A : Adjacency n) (w : Weights n) (k factor : ℕ) : Bool :=
  decide (0 < n ∧ n ≤ k ∧ 0 < factor) &&
    let d := floor k factor
    let D := demands A w
    RationalBoundedWalkWeights.accepts A (removed A w d) (targets D) (lossBudget A w d)

private theorem cap_exact (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) :
    (cap A w e : ℝ≥0) = actualEdgeWeight (graph A) (fun a => min 1 (weights w a)) e := by
  rw [cap, NNRat.cast_min, NNRat.cast_one, originalWeight_eq]
  by_cases arc : (graph A).Adj e.1 e.2
  · rw [actualEdgeWeight_of_adj _ _ arc, actualEdgeWeight_of_adj _ _ arc]
  · rw [actualEdgeWeight_of_not_adj _ _ arc, actualEdgeWeight_of_not_adj _ _ arc]
    exact min_eq_right zero_le

private theorem removed_exact (A : Adjacency n) (w : Weights n) (d : ℚ≥0)
    (e : Fin n × Fin n) :
    (removed A w d e : ℝ≥0) =
      lightWeight (graph A) (fun a => min 1 (weights w a)) (d : ℝ≥0) e := by
  have compare : cap A w e ≤ d ↔
      actualEdgeWeight (graph A) (fun a => min 1 (weights w a)) e ≤ (d : ℝ≥0) := by
    rw [← cap_exact, NNRat.cast_le]
  by_cases small : cap A w e ≤ d
  · have actual := compare.mp small
    simp only [removed, small, ite_true, cap_exact, lightWeight, actual]
  · have actual : ¬actualEdgeWeight (graph A) (fun a => min 1 (weights w a)) e ≤ (d : ℝ≥0) :=
      fun h => small (compare.mpr h)
    simp only [removed, small, ite_false, NNRat.cast_zero, lightWeight, actual]

private theorem original_cast (A : Adjacency n) (w : Weights n) :
    (originalTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (weights w) := by
  simp only [originalTotal, NNRat.cast_sum, originalWeight_eq]
  exact_mod_cast sum_actualEdgeWeight (graph A) (weights w)

private theorem capped_cast (A : Adjacency n) (w : Weights n) :
    (cappedTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (fun a => min 1 (weights w a)) := by
  simp only [cappedTotal, NNRat.cast_sum, cap_exact]
  exact_mod_cast sum_actualEdgeWeight (graph A) (fun a => min 1 (weights w a))

private theorem removed_le (A : Adjacency n) (w : Weights n) (d : ℚ≥0) :
    removedTotal A w d ≤ cappedTotal A w := by
  apply Finset.sum_le_sum
  intro e _
  unfold removed
  split
  · exact le_refl _
  · exact zero_le

private theorem retained_le (A : Adjacency n) (w : Weights n) (d : ℚ≥0) :
    retainedTotal A w d ≤ originalTotal A w :=
  tsub_le_self.trans (Finset.sum_le_sum fun _ _ => min_le_right _ _)

theorem retained_paid (A : Adjacency n) (w : Weights n) (d : ℚ≥0) :
    retainedTotal A w d ≤ (1-lossBudget A w d)*originalTotal A w := by
  let W := originalTotal A w
  let K := retainedTotal A w d
  let loss := lossBudget A w d
  have KW : K ≤ W := retained_le A w d
  by_cases zero : W = 0
  · simpa only [W, K, loss, zero, mul_zero] using KW
  have paid : loss * W ≤ W-K :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le).trans_eq (div_mul_cancel₀ _ zero)
  have loss_le : loss ≤ 1 := by
    apply (NNRat.cast_le (K := ℝ)).mp
    have capQ : loss ≤ 1/4 := min_le_left _ _
    have cap_loss : (loss : ℝ) ≤ 1/4 := by
      simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using
        (NNRat.cast_le (K := ℝ)).mpr capQ
    simpa only [NNRat.cast_one] using cap_loss.trans (by norm_num : (1/4 : ℝ) ≤ 1)
  have scale_eq : ((1-loss : ℚ≥0) : ℝ) = 1-(loss : ℝ) := by
    have h := congrArg (fun a : ℚ≥0 => (a : ℝ)) (tsub_add_cancel_of_le loss_le)
    simp only [NNRat.cast_add, NNRat.cast_one] at h
    linarith
  have budget_eq : ((W-K : ℚ≥0) : ℝ) = (W : ℝ)-(K : ℝ) := by
    have h := congrArg (fun a : ℚ≥0 => (a : ℝ)) (tsub_add_cancel_of_le KW)
    simp only [NNRat.cast_add] at h
    linarith
  change K ≤ (1-loss)*W
  apply (NNRat.cast_le (K := ℝ)).mp
  have hp := (NNRat.cast_le (K := ℝ)).mpr paid
  rw [NNRat.cast_mul, budget_eq] at hp
  rw [NNRat.cast_mul, scale_eq]
  linarith

/-- The weights retained by deletion fit after the allowed rescaling. -/
theorem retained_sum_paid (A : Adjacency n) (w : Weights n) (d : ℚ≥0) :
    (∑ e, if min 1 (originalWeight A w e) ≤ d then 0
      else min 1 (originalWeight A w e)) ≤ (1-lossBudget A w d)*originalTotal A w := by
  have splitMass : (∑ e, if cap A w e ≤ d then 0 else cap A w e) + removedTotal A w d =
      cappedTotal A w := by
    rw [removedTotal, cappedTotal, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold removed
    split <;> simp
  have same := add_right_cancel (splitMass.trans (tsub_add_cancel_of_le (removed_le A w d)).symm)
  exact same.le.trans (retained_paid A w d)

/-- Accepted inputs bound the removed length on all original demanded paths. -/
theorem accepts_loss (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (accepted : accepts A w k factor = true) :
    let d := floor k factor
    0 < n ∧ n ≤ k ∧ 0 < factor ∧
      ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
        ∀ p : SimplePath (graph A) s t,
          p.edgeWeight (lightWeight (graph A) (fun e => min 1 (weights w e)) (d : ℝ≥0)) ≤
            (lossBudget A w d : ℝ≥0) := by
  obtain ⟨size, check⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨hn, nk, positive⟩ := of_decide_eq_true size
  refine ⟨hn, nk, positive, ?_⟩
  intro s t demand p
  let d := floor k factor
  have listed : t ∈ targets (demands A w) s := by
    apply List.mem_filterMap.mpr
    exact ⟨(s,t), (demands_iff A w (s,t)).mpr demand, by simp⟩
  simpa only [removed_exact] using RationalBoundedWalkWeights.path_weight_le_of_accepts
    A (removed A w d) (targets (demands A w)) (lossBudget A w d) check listed p

theorem accepts_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : accepts A w k factor = true) :
    let W := totalEdgeWeight (graph A) (weights w)
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges (graph A) ∧
          IsIntegralEdgeCut (graph A) (X i) (edgeThresholdDemands (graph A) (weights w))) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          16 * α * (weights w e : ℝ) := by
  obtain ⟨hn, nk, pos, loss_bound⟩ := accepts_loss A w k factor accepted
  let d := floor k factor
  let loss := lossBudget A w d
  let G := graph A
  let w₀ := weights w
  have d_eq : (d : ℝ≥0) = originalLightCutoff k factor := by
    simp only [d, floor, originalLightCutoff, NNRat.cast_inv, NNRat.cast_mul,
      NNRat.cast_natCast, NNRat.cast_ofNat]
  have cap_loss : (loss : ℝ≥0) ≤ 1/4 := by
    have capQ : loss ≤ 1/4 := min_le_left _ _
    simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using
      (NNRat.cast_le (K := ℝ≥0)).mpr capQ
  apply edge_uniform_of_path_light_budget_at_scale hn nk G w₀ (exactFactor ▸ pos)
    (fun _ => (d : ℝ≥0)) (fun _ => by rw [d_eq, exactFactor]) (loss : ℝ≥0) cap_loss
  · exact loss_bound
  · have paid : retainedTotal A w d ≤ (1-loss)*originalTotal A w := retained_paid A w d
    have paid_total : cappedTotal A w ≤ (1-loss)*originalTotal A w + removedTotal A w d := by
      rw [← tsub_add_cancel_of_le (removed_le A w d)]
      exact add_le_add paid le_rfl
    have loss_le : loss ≤ 1 := by
      apply (NNRat.cast_le (K := ℝ≥0)).mp
      rw [NNRat.cast_one]
      exact cap_loss.trans (by apply NNReal.coe_le_coe.mp; push_cast; norm_num)
    have cast_scale : ((1-loss : ℚ≥0) : ℝ≥0) = 1-(loss : ℝ≥0) := by
      have paid := congrArg (fun a : ℚ≥0 => (a : ℝ≥0)) (tsub_add_cancel_of_le loss_le)
      simp only [NNRat.cast_add, NNRat.cast_one] at paid
      have right : (loss : ℝ≥0) ≤ 1 := by
        simpa only [NNRat.cast_one] using (NNRat.cast_le (K := ℝ≥0)).mpr loss_le
      exact add_right_cancel (paid.trans (tsub_add_cancel_of_le right).symm)
    simpa only [capped_cast, NNRat.cast_add, NNRat.cast_mul, cast_scale, original_cast,
      removedTotal, NNRat.cast_sum, removed_exact, tailLightWeight] using
      (NNRat.cast_le (K := ℝ≥0)).mpr paid_total

end DirectedFlowCutGap.RationalWeightedLightBudget
