import DirectedFlowCutGap.StoredCorridorMaskBitDraw
import DirectedFlowCutGap.StoredCorridorFlaggedHistory
import DirectedFlowCutGap.StoredCorridorMaskedBuildWork
import DirectedFlowCutGap.StoredCorridorMaskedHistory
import DirectedFlowCutGap.BinaryLightCorridorHistory
import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.CountedLightFamilyBuilder
import DirectedFlowCutGap.RationalClippedThresholdDistance
import DirectedFlowCutGap.RationalDemandLightLayerGuard
import DirectedFlowCutGap.RationalWeightedLightBudget
import DirectedFlowCutGap.RationalPrunedEdgeFamily
import DirectedFlowCutGap.BinaryRawRational
import DirectedFlowCutGap.RationalUniversalEdgeFactor
import DirectedFlowCutGap.StoredPriceOracleHistory

/-! Build a uniform cut list after checking the clipped or rescaled rational
instance at the original factor. -/

namespace DirectedFlowCutGap.RationalDemandLightFamily

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalOriginalEdgeFamily (floor lightMass horizon build build_length build_spec)
open RationalPrunedEdgeFamily (preserves)
open ExactFlowCutGap

variable {n : ℕ}

private def weightTable (f : Edge n → ℚ≥0) : Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (f (u,v)))).1

/-- Clip actual weights at one while preserving their rational encoding. -/
def clippedTable (A : Adjacency n) (w : Weights n) : Weights n :=
  weightTable fun e => min 1 (originalWeight A w e)

private def rescaledTable (A : Adjacency n) (w : Weights n) (d scale : ℚ≥0) : Weights n :=
  let clipped := clippedTable A w
  weightTable fun e =>
    let q := originalWeight A clipped e
    if q ≤ d then 0 else min 1 (q/scale)

private def adjusted (A : Adjacency n) (w : Weights n) (k j factor : ℕ) : Weights n :=
  let clipped := clippedTable A w
  if lightMass A clipped factor k ≤ 1/4 then clipped
  else rescaledTable A w (floor k factor) (1-(j : ℚ≥0)*floor k factor)

private def ValidAdjustment (A : Adjacency n) (w q : Weights n) (k factor : ℕ) : Prop :=
  originalTotal A q ≤ originalTotal A w ∧
  lightMass A q factor k ≤ 1/4 ∧
  demands A w ⊆ demands A q ∧
  ∀ e, originalWeight A q e ≤ 2 * originalWeight A w e

private theorem weightTable_actual (A : Adjacency n) (f : Edge n → ℚ≥0) (e : Edge n)
    (arc : (graph A).Adj e.1 e.2) : originalWeight A (weightTable f) e = f e := by
  rcases e with ⟨u,v⟩
  have actual : A[u.val][v.val] = true := arc
  simp [weightTable, RationalEdgeDecomposition.originalWeight, actual,
    RationalEdgeDecomposition.weightQ, BinaryFractionalWalkOracle.decodeCost,
    RationalEdgeThresholds.cost, BinaryRawRational.encode_eq]

private theorem clippedTable_weight (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight A (clippedTable A w) e = min 1 (originalWeight A w e) := by
  by_cases arc : (graph A).Adj e.1 e.2
  · exact weightTable_actual A _ e arc
  · have noArc : A[e.1.val][e.2.val] ≠ true := arc
    simp [RationalEdgeDecomposition.originalWeight, noArc]

private theorem clippedTable_value (A : Adjacency n) (w : Weights n) (e : Edge n)
    (arc : (graph A).Adj e.1 e.2) : weights (clippedTable A w) e = min 1 (weights w e) := by
  have casted := congrArg (fun x : ℚ≥0 => (x : ℝ≥0)) (clippedTable_weight A w e)
  rw [NNRat.cast_min, NNRat.cast_one, RationalEdgeDecomposition.originalWeight_eq,
    RationalEdgeDecomposition.originalWeight_eq, actualEdgeWeight_of_adj _ _ arc,
    actualEdgeWeight_of_adj _ _ arc] at casted
  exact casted

private theorem total_cast (A : Adjacency n) (w : Weights n) :
    (originalTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (weights w) := by
  simp only [originalTotal, NNRat.cast_sum, RationalEdgeDecomposition.originalWeight_eq]
  exact_mod_cast WeakDecomposition.sum_actualEdgeWeight (graph A) (weights w)

private theorem rescaledTable_weight (A : Adjacency n) (w : Weights n) (d scale : ℚ≥0)
    (e : Edge n) :
    let q := originalWeight A (clippedTable A w) e
    originalWeight A (rescaledTable A w d scale) e = if q ≤ d then 0 else min 1 (q/scale) := by
  by_cases arc : (graph A).Adj e.1 e.2
  · exact weightTable_actual A
      (fun a => if originalWeight A (clippedTable A w) a ≤ d then 0
        else min 1 (originalWeight A (clippedTable A w) a / scale)) e arc
  · have noArc : A[e.1.val][e.2.val] ≠ true := arc
    simp [RationalEdgeDecomposition.originalWeight, noArc]

private theorem rescaledTable_weight_le (A : Adjacency n) (w : Weights n) (d scale : ℚ≥0)
    (lower : (1/2 : ℚ≥0) ≤ scale) (e : Edge n) :
    originalWeight A (rescaledTable A w d scale) e ≤ 2 * originalWeight A w e := by
  have positive : 0 < scale := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le lower
  rw [rescaledTable_weight]
  split
  · exact zero_le
  · apply (min_le_right _ _).trans
    apply (div_le_iff₀ positive).mpr
    have bound : originalWeight A (clippedTable A w) e ≤ originalWeight A w e :=
      (clippedTable_weight A w e).le.trans (min_le_right _ _)
    apply bound.trans
    calc
      _ = (2 * originalWeight A w e) * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower zero_le

private theorem rescaledTable_no_light (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (scale : ℚ≥0) (positive : 0 < scale) (upper : scale ≤ 1) (short : floor k factor < 1) :
    lightMass A (rescaledTable A w (floor k factor) scale) factor k = 0 := by
  unfold lightMass
  rw [Finset.sum_eq_zero, mul_zero]
  intro e member
  have tiny := (Finset.mem_filter.mp member).2
  rw [rescaledTable_weight]
  split
  · rfl
  · rename_i keep
    let q := originalWeight A (clippedTable A w) e
    have q_le : q ≤ q / scale := by
      apply (le_div_iff₀ positive).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left upper (show 0 ≤ q from zero_le)
    have big : floor k factor < min 1 (q/scale) :=
      lt_min short ((lt_of_not_ge keep).trans_le q_le)
    rw [rescaledTable_weight] at tiny
    simp only [keep, ite_false] at tiny
    exact (not_lt_of_ge big.le tiny).elim

private theorem rescaledTable_total_of_kept_le (A : Adjacency n) (w : Weights n)
    (d scale : ℚ≥0) (positive : 0 < scale)
    (paid : (∑ e, if originalWeight A (clippedTable A w) e ≤ d then 0
      else originalWeight A (clippedTable A w) e) ≤ originalTotal A w * scale) :
    originalTotal A (rescaledTable A w d scale) ≤ originalTotal A w := by
  let q := originalWeight A (clippedTable A w)
  let kept (e : Edge n) := if q e ≤ d then 0 else q e
  calc
    _ ≤ ∑ e, kept e / scale := by
      apply Finset.sum_le_sum
      intro e _
      rw [rescaledTable_weight]
      by_cases light : q e ≤ d <;> simp [q, kept, light]
    _ = (∑ e, kept e) / scale := (Finset.sum_div ..).symm
    _ ≤ _ := (div_le_iff₀ positive).mpr paid

private theorem counted_kept_paid (A : Adjacency n) (w : Weights n) {k j factor : ℕ}
    (hk : 0 < k) (positiveFactor : 0 < factor) (jk : j ≤ k)
    (size : (j : ℚ≥0) * originalTotal A (clippedTable A w) ≤ k)
    (large : ¬lightMass A (clippedTable A w) factor k ≤ 1/4) :
    let d := floor k factor
    let scale := 1-(j : ℚ≥0)*d
    (∑ e, if originalWeight A (clippedTable A w) e ≤ d then 0
      else originalWeight A (clippedTable A w) e) ≤ originalTotal A w * scale := by
  classical
  let d := floor k factor
  let q := originalWeight A (clippedTable A w)
  let C := originalTotal A (clippedTable A w)
  let loss := (j : ℚ≥0) * d
  let scale := 1-loss
  let retained (e : Edge n) := if q e ≤ d then 0 else q e
  let removed := ∑ e ∈ Finset.univ.filter (fun e => q e ≤ d), q e
  have cutoffProps := originalLightCutoff_bounds jk hk positiveFactor
  have d_cast : (d : ℝ) = (originalLightCutoff k factor : ℝ) := by
    simp [d, floor, originalLightCutoff]
  have lossReal : (loss : ℝ) ≤ 1/4 := by
    simpa only [loss, NNRat.cast_mul, NNRat.cast_natCast, d_cast] using cutoffProps.2
  have lossLe : loss ≤ 1 := by
    apply (NNRat.cast_le (K := ℝ)).mp
    simpa only [NNRat.cast_one] using lossReal.trans (by norm_num : (1/4 : ℝ) ≤ 1)
  have scaleReal : (scale : ℝ) = 1-(loss : ℝ) := by
    have paid : scale + loss = 1 := tsub_add_cancel_of_le lossLe
    have casted := congrArg (fun a : ℚ≥0 => (a : ℝ)) paid
    simp only [NNRat.cast_add, NNRat.cast_one] at casted
    linarith
  have strict_removed : lightMass A (clippedTable A w) factor k ≤ (factor : ℚ≥0) * removed := by
    apply mul_le_mul_of_nonneg_left _ zero_le
    exact Finset.sum_le_sum_of_subset (fun _ hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩)
  have greater : (1/4 : ℚ≥0) < (factor : ℚ≥0) * removed :=
    (lt_of_not_ge large).trans_le strict_removed
  have enough : (k : ℝ)*(d : ℝ) ≤ (removed : ℝ) := by
    have αpos : (0 : ℝ) < factor := by exact_mod_cast positiveFactor
    have hquarter : (factor : ℝ) * ((k : ℝ)*(d : ℝ)) = 1/4 := by
      simpa only [d_cast] using cutoffProps.1
    have hgreater : (1/4 : ℝ) < (factor : ℝ) * (removed : ℝ) := by
      simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat, NNRat.cast_mul,
        NNRat.cast_natCast] using (NNRat.cast_lt (K := ℝ)).mpr greater
    exact le_of_lt ((mul_lt_mul_iff_right₀ αpos).mp (hquarter.trans_lt hgreater))
  have lossPaid : (C : ℝ)*(loss : ℝ) ≤ (removed : ℝ) := by
    have sizeReal : (j : ℝ)*(C : ℝ) ≤ (k : ℝ) := by
      simpa only [C, NNRat.cast_mul, NNRat.cast_natCast] using (NNRat.cast_le (K := ℝ)).mpr size
    simpa only [loss, NNRat.cast_mul, NNRat.cast_natCast, mul_left_comm, mul_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_right sizeReal (NNRat.cast_nonneg d)).trans enough
  have splitMass : (∑ e, retained e) + removed = C := by
    rw [show removed = ∑ e, (if q e ≤ d then q e else 0) from Finset.sum_filter ..,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change retained e + (if q e ≤ d then q e else 0) = q e
    by_cases light : q e ≤ d <;> simp [retained, light]
  have usable : (∑ e, retained e) ≤ C * scale := by
    apply (NNRat.cast_le (K := ℝ)).mp
    have splitReal := congrArg (fun a : ℚ≥0 => (a : ℝ)) splitMass
    simp only [NNRat.cast_add] at splitReal
    rw [NNRat.cast_mul, scaleReal]
    linarith [lossPaid]
  have C_le : C ≤ originalTotal A w :=
    Finset.sum_le_sum fun e _ => (clippedTable_weight A w e).le.trans (min_le_right _ _)
  exact usable.trans (mul_le_mul_of_nonneg_right C_le zero_le)

private theorem clippedTable_demands (A : Adjacency n) (w : Weights n) :
    demands A w ⊆ demands A (clippedTable A w) := by
  rintro ⟨s,t⟩ original
  apply (demands_iff A _ _).mpr
  apply (coe_le_edgeDistance_iff (graph A) _ s t 1).mpr
  intro p
  have same : p.edgeWeight (weights (clippedTable A w)) =
      p.edgeWeight (fun e => min 1 (weights w e)) := by
    apply Finset.sum_congr rfl
    intro e member
    exact clippedTable_value A w e (p.edge_adj member)
  rw [same]
  exact one_le_clamped_path p (weights w)
    ((coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp ((demands_iff A w _).mp original) p)

private theorem rescaledTable_demands (A : Adjacency n) (w : Weights n)
    (d scale : ℚ≥0) (positive : 0 < scale) (loss : ℝ≥0)
    (scale_eq : (scale : ℝ≥0) = 1-loss)
    (paths : ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      ∀ p : SimplePath (graph A) s t,
        p.edgeWeight (lightWeight (graph A) (fun e => min 1 (weights w e)) (d : ℝ≥0)) ≤ loss) :
    demands A w ⊆ demands A (rescaledTable A w d scale) := by
  classical
  let G := graph A
  let capped (e : Edge n) := min 1 (weights w e)
  let actual (e : Edge n) := actualEdgeWeight G capped e
  let kept (e : Edge n) := if actual e ≤ (d : ℝ≥0) then 0 else actual e
  let removed := lightWeight G capped (d : ℝ≥0)
  have positiveReal : 0 < (scale : ℝ≥0) := (NNRat.cast_pos (K := ℝ≥0)).mpr positive
  intro e demanded
  obtain ⟨s,t⟩ := e
  apply (demands_iff A _ _).mpr
  apply (coe_le_edgeDistance_iff G _ s t 1).mpr
  intro p
  have demand := (demands_iff A w (s,t)).mp demanded
  have original_length : 1 ≤ p.edgeWeight capped :=
    one_le_clamped_path p (weights w) ((coe_le_edgeDistance_iff G _ s t 1).mp demand p)
  have divided : p.edgeWeight capped = p.edgeWeight kept + p.edgeWeight removed := by
    unfold SimplePath.edgeWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro arc inside
    have value : capped arc = actual arc := (actualEdgeWeight_of_adj G capped (p.edge_adj inside)).symm
    rw [value]
    change actual arc = (if actual arc ≤ (d : ℝ≥0) then 0 else actual arc) +
      (if actual arc ≤ (d : ℝ≥0) then actual arc else 0)
    split <;> simp
  have enough : (scale : ℝ≥0) ≤ p.edgeWeight kept := by
    rw [scale_eq]
    apply tsub_le_iff_right.mpr
    exact original_length.trans (divided.trans_le (add_le_add_right (paths s t demand p) _))
  have rescaled : p.edgeWeight (weights (rescaledTable A w d scale)) =
      p.edgeWeight (fun arc => min 1 (kept arc / (scale : ℝ≥0))) := by
    apply Finset.sum_congr rfl
    intro arc inside
    have adj := p.edge_adj inside
    let q := originalWeight A (clippedTable A w) arc
    have value : (q : ℝ≥0) = actual arc := by
      rw [show q = originalWeight A (clippedTable A w) arc from rfl,
        RationalEdgeDecomposition.originalWeight_eq, actualEdgeWeight_of_adj _ _ adj,
        clippedTable_value A w arc adj, show actual arc = capped arc from actualEdgeWeight_of_adj _ _ adj]
    have normalized := congrArg (fun x : ℚ≥0 => (x : ℝ≥0)) (rescaledTable_weight A w d scale arc)
    rw [RationalEdgeDecomposition.originalWeight_eq, actualEdgeWeight_of_adj _ _ adj] at normalized
    rw [normalized]
    change ((if q ≤ d then 0 else min 1 (q / scale) : ℚ≥0) : ℝ≥0) = _
    by_cases light : q ≤ d
    · have compare : actual arc ≤ (d : ℝ≥0) := by
        rw [← value]
        exact (NNRat.cast_le (K := ℝ≥0)).mpr light
      simp [light, kept, compare]
    · have compare : ¬actual arc ≤ (d : ℝ≥0) := by
        rw [← value, NNRat.cast_le]
        exact light
      simp [light, kept, compare, NNRat.cast_min, NNRat.cast_div, value]
  rw [rescaled]
  apply one_le_clamped_path
  rw [show p.edgeWeight (fun arc => kept arc / (scale : ℝ≥0)) =
    p.edgeWeight kept / (scale : ℝ≥0) from (Finset.sum_div ..).symm]
  exact (le_div_iff₀ positiveReal).mpr (by simpa only [one_mul] using enough)

private theorem valid_clipped (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (small : lightMass A (clippedTable A w) factor k ≤ 1/4) :
    ValidAdjustment A w (clippedTable A w) k factor := by
  have tally : originalTotal A (clippedTable A w) ≤ originalTotal A w := by
    unfold originalTotal
    exact Finset.sum_le_sum fun e _ => (clippedTable_weight A w e).le.trans (min_le_right _ _)
  refine ⟨tally, small, clippedTable_demands A w, fun e => ?_⟩
  rw [clippedTable_weight]
  calc
    _ ≤ originalWeight A w e := min_le_right _ _
    _ ≤ _ := by
      rw [two_mul]
      exact le_add_of_nonneg_right zero_le

private theorem rescale_setup {k factor : ℕ} (hk : 0 < k) (pos : 0 < factor)
    (loss : ℚ≥0) (bounded : loss ≤ 1/4) :
    (1/2 : ℚ≥0) ≤ 1-loss ∧ ((1-loss : ℚ≥0) : ℝ≥0) = 1-(loss : ℝ≥0) ∧
      floor k factor < 1 := by
  let d := floor k factor
  let scale := 1-loss
  have lossReal : (loss : ℝ) ≤ 1/4 := by
    simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using
      (NNRat.cast_le (K := ℝ)).mpr bounded
  have loss_le : loss ≤ 1 := by
    apply (NNRat.cast_le (K := ℝ)).mp
    simpa only [NNRat.cast_one] using lossReal.trans (by norm_num : (1/4 : ℝ) ≤ 1)
  have scaleNN : (scale : ℝ≥0) = 1-(loss : ℝ≥0) := by
    have scale_and_loss : scale + loss = 1 := tsub_add_cancel_of_le loss_le
    have cast_paid : (scale : ℝ≥0) + (loss : ℝ≥0) = 1 := by
      simpa only [NNRat.cast_add, NNRat.cast_one] using congrArg (fun a : ℚ≥0 => (a : ℝ≥0)) scale_and_loss
    have enough : (loss : ℝ≥0) ≤ 1 := by
      simpa only [NNRat.cast_one] using (NNRat.cast_le (K := ℝ≥0)).mpr loss_le
    exact add_right_cancel (cast_paid.trans (tsub_add_cancel_of_le enough).symm)
  have half : (1/2 : ℚ≥0) ≤ scale := by
    apply (NNRat.cast_le (K := ℝ)).mp
    have scale_and_loss : scale + loss = 1 := tsub_add_cancel_of_le loss_le
    have cast_paid := congrArg (fun a : ℚ≥0 => (a : ℝ)) scale_and_loss
    simp only [NNRat.cast_add, NNRat.cast_one] at cast_paid
    simp only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat]
    linarith
  have short : d < 1 := by
    apply (NNRat.cast_lt (K := ℝ)).mp
    have dReal : (d : ℝ) = (originalLightCutoff k factor : ℝ) := by
      simp [d, floor, originalLightCutoff]
    rw [dReal, NNRat.cast_one]
    have upper := (originalLightCutoff_bounds (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hk)) hk pos).2
    push_cast at upper
    linarith
  exact ⟨half, scaleNN, short⟩

private theorem rescaled_numeric_of_paid
    (A : Adjacency n) (w : Weights n) (k factor : ℕ) (hk : 0 < k) (pos : 0 < factor)
    (loss : ℚ≥0) (bounded : loss ≤ 1/4)
    (paid : (∑ e, if originalWeight A (clippedTable A w) e ≤ floor k factor then 0
      else originalWeight A (clippedTable A w) e) ≤ originalTotal A w * (1-loss)) :
    let q := rescaledTable A w (floor k factor) (1-loss)
    originalTotal A q ≤ originalTotal A w ∧ lightMass A q factor k ≤ 1/4 ∧
      ∀ e, originalWeight A q e ≤ 2 * originalWeight A w e := by
  obtain ⟨half, _, short⟩ := rescale_setup hk pos loss bounded
  have scalePos := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le half
  refine ⟨rescaledTable_total_of_kept_le A w _ _ scalePos paid, ?_, ?_⟩
  · rw [rescaledTable_no_light A w k factor _ scalePos tsub_le_self short]
    positivity
  · exact rescaledTable_weight_le A w _ _ half

private theorem valid_rescaled_of_paid
    (A : Adjacency n) (w : Weights n) (k factor : ℕ) (hk : 0 < k) (pos : 0 < factor)
    (loss : ℚ≥0) (bounded : loss ≤ 1/4)
    (paid : (∑ e, if originalWeight A (clippedTable A w) e ≤ floor k factor then 0
      else originalWeight A (clippedTable A w) e) ≤ originalTotal A w * (1-loss))
    (paths : ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      ∀ p : SimplePath (graph A) s t,
        p.edgeWeight (lightWeight (graph A) (fun e => min 1 (weights w e)) (floor k factor : ℝ≥0)) ≤
          (loss : ℝ≥0)) :
    ValidAdjustment A w (rescaledTable A w (floor k factor) (1-loss)) k factor := by
  obtain ⟨half, scaleNN, _⟩ := rescale_setup hk pos loss bounded
  have scalePos := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le half
  obtain ⟨total, small, ratios⟩ := rescaled_numeric_of_paid A w k factor hk pos loss bounded paid
  exact ⟨total, small, rescaledTable_demands A w _ _ scalePos (loss : ℝ≥0) scaleNN paths, ratios⟩

private theorem valid_rescaled (A : Adjacency n) (w : Weights n) (k j factor : ℕ)
    (accepted : RationalDemandLightLayerGuard.accepts A w k j factor = true)
    (positive : 0 < factor) (large : ¬lightMass A (clippedTable A w) factor k ≤ 1/4) :
    let d := floor k factor
    ValidAdjustment A w (rescaledTable A w d (1-(j : ℚ≥0)*d)) k factor := by
  obtain ⟨hn, nk, jk, size, count⟩ := RationalDemandLightLayerGuard.accepts_path_count A w k j factor accepted
  have hk := hn.trans_le nk
  let d := floor k factor
  let loss := (j : ℚ≥0)*d
  have casted : (d : ℝ≥0) = originalLightCutoff k factor := by
    simp only [d, floor, originalLightCutoff, NNRat.cast_inv, NNRat.cast_mul,
      NNRat.cast_natCast, NNRat.cast_ofNat]
  have lossReal : (loss : ℝ) ≤ 1/4 := by
    have dReal : (d : ℝ) = (originalLightCutoff k factor : ℝ) := by
      simp [d, floor, originalLightCutoff]
    simpa only [loss, NNRat.cast_mul, NNRat.cast_natCast, dReal] using
      (originalLightCutoff_bounds jk hk positive).2
  have clipped_total : (originalTotal A (clippedTable A w) : ℝ≥0) =
      totalEdgeWeight (graph A) (fun e => min 1 (weights w e)) := by
    rw [total_cast]
    apply Finset.sum_congr rfl
    intro e member
    exact clippedTable_value A w e ((mem_graphEdges _ _).mp member)
  have sizeQ : (j : ℚ≥0) * originalTotal A (clippedTable A w) ≤ k := by
    apply (NNRat.cast_le (K := ℝ≥0)).mp
    simpa only [NNRat.cast_mul, NNRat.cast_natCast, clipped_total] using size
  have lossQ : loss ≤ 1/4 := by
    apply (NNRat.cast_le (K := ℝ)).mp
    simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using lossReal
  apply valid_rescaled_of_paid A w k factor hk positive loss lossQ
    (counted_kept_paid A w hk positive jk sizeQ large)
  intro s t far p
  rw [show (floor k factor : ℝ≥0) = originalLightCutoff k factor from casted]
  simpa only [loss, NNRat.cast_mul, NNRat.cast_natCast, casted] using
    light_path_weight_le p (fun e => min 1 (weights w e)) (originalLightCutoff k factor) (count s t far p)

/-- For a successful original demand check, build the finite cut family using
the clipped or rescaled weights and the supplied original factor. -/
def tryCuts (A : Adjacency n) (w : Weights n) (k j factor : ℕ) : Option (List (Finset (Edge n))) :=
  if RationalDemandLightLayerGuard.accepts A w k j factor then
    if factor = 0 then some (RationalOriginalEdgeFamily.adaptive A w 0).cuts
    else some (build A (adjusted A w k j factor) factor k).cuts
  else none

/-- The light-count test is the constructor's only acceptance condition. -/
theorem tryCuts_acceptance (A : Adjacency n) (w : Weights n) (k j factor : ℕ) :
    (tryCuts A w k j factor).isSome = RationalDemandLightLayerGuard.accepts A w k j factor := by
  unfold tryCuts
  split
  · rename_i accepted
    rw [accepted]
    split <;> rfl
  · rename_i rejected
    simp [rejected]

private theorem build_valid_adjustment (A : Adjacency n) (w q : Weights n)
    (k factor : ℕ) (hn : 0 < n) (hk : 0 < k) (positive : 0 < factor)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    (adjusted_valid : ValidAdjustment A w q k factor) :
    let cuts := (build A q factor k).cuts
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  obtain ⟨total, small, included, bound⟩ := adjusted_valid
  have hTotal : totalEdgeWeight (graph A) (weights q) ≤ totalEdgeWeight (graph A) (weights w) := by
    rw [← total_cast A q, ← total_cast A w]
    exact (NNRat.cast_le (K := ℝ≥0)).mpr total
  have oracle : HasEdgeRoundingFactor (graph A) (weights q) ((factor : ℚ≥0) : ℝ) := by
    simpa only [NNRat.cast_natCast, exactFactor] using efg_round_atMost hn (graph A) (weights q) hTotal
  have positiveFactor : 0 < (factor : ℚ≥0) := Nat.cast_pos.mpr positive
  have valid := build_spec A q (factor : ℚ≥0) hk positiveFactor small oracle
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [build_length]
    exact RationalWeakFamily.edgeRounds_pos _ _
  · rw [build_length]
    unfold horizon RationalWeakFamily.edgeRounds RationalWeakFamily.edgeMagnitude
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply Nat.size_le_size
    apply Nat.ceil_mono
    gcongr
  · intro X listed
    obtain ⟨edges, cut⟩ := (valid.1 X listed).1
    exact ⟨edges, fun s t demand => cut s t (included demand)⟩
  · intro e
    have wgt := (NNRat.cast_le (K := ℝ)).mpr (bound e)
    simp only [NNRat.cast_mul, NNRat.cast_ofNat] at wgt
    calc
      _ ≤ 8 * (originalWeight A q e : ℝ) * (factor : ℝ) := by
        simpa only [NNRat.cast_natCast] using valid.2 e
      _ ≤ 8 * (2 * (originalWeight A w e : ℝ)) * (factor : ℝ) := by gcongr
      _ = _ := by ring

/-- Every returned list is a valid original cut family with a horizon
computed at the original total weight and a marginal using the given exact
factor. The exact factor is supplied to the executable. -/
theorem tryCuts_sound (A : Adjacency n) (w : Weights n) (k j factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : tryCuts A w k j factor = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  unfold tryCuts at result
  split at result
  · rename_i accepted
    obtain ⟨sizeChecks, _⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨hn, nk, _, _⟩ := of_decide_eq_true sizeChecks
    split at result
    · rename_i zero
      obtain rfl := Option.some.inj result
      have oracle : HasEdgeRoundingFactor (graph A) (weights w) 0 := by
        simpa [← exactFactor, zero] using efg_round_atMost hn (graph A) (weights w) le_rfl
      have valid := (RationalOriginalEdgeFamily.adaptive_spec_all hn A w 0 (by simpa using oracle)).1
      have positive := RationalWeakFamily.edgeRounds_pos k (2 * (0 : ℚ≥0) * originalTotal A w + (n : ℚ≥0)^2)
      refine ⟨?_, ?_, valid, fun e => ?_⟩
      · simp [RationalOriginalEdgeFamily.adaptive]
      · simpa [RationalOriginalEdgeFamily.adaptive, zero, horizon] using Nat.succ_le_of_lt positive
      · simp [RationalOriginalEdgeFamily.adaptive, zero]
    · rename_i positive
      obtain rfl := Option.some.inj result
      let q := adjusted A w k j factor
      have adjusted_valid : ValidAdjustment A w q k factor := by
        unfold q adjusted
        dsimp only
        split
        · rename_i small
          exact valid_clipped A w k factor small
        · rename_i large
          exact valid_rescaled A w k j factor accepted (Nat.pos_of_ne_zero positive) large
      exact build_valid_adjustment A w q k factor hn (hn.trans_le nk)
        (Nat.pos_of_ne_zero positive) exactFactor adjusted_valid
  · contradiction

/-- Compute the original universal factor before checking and constructing the
short family. The existing factor evaluator enumerates the general case. -/
def tryCutsUsingExactFactor (A : Adjacency n) (w : Weights n) (k j : ℕ) :
    Option (List (Finset (Edge n))) :=
  tryCuts A w k j (RationalUniversalEdgeFactor.compute n (originalTotal A w))

theorem tryCutsUsingExactFactor_sound (A : Adjacency n) (w : Weights n) (k j : ℕ)
    {cuts : List (Finset (Edge n))}
    (result : tryCutsUsingExactFactor A w k j = some cuts) :
    let factor := efg n (totalEdgeWeight (graph A) (weights w))
    0 < cuts.length ∧ cuts.length ≤ horizon A w (factor : ℚ≥0) k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  have exactFactor : RationalUniversalEdgeFactor.compute n (originalTotal A w) =
      efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [RationalUniversalEdgeFactor.compute_eq, total_cast]
  simpa only [exactFactor] using tryCuts_sound A w k j _ exactFactor result

private def weightedAdjustment (A : Adjacency n) (w : Weights n) (k factor : ℕ) : Weights n :=
  let d := floor k factor
  rescaledTable A w d (1-RationalWeightedLightBudget.lossBudget A w d)

private theorem weightedAdjustment_valid (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (pass : RationalWeightedLightBudget.accepts A w k factor = true) :
    ValidAdjustment A w (weightedAdjustment A w k factor) k factor := by
  obtain ⟨hn, nk, pos, pathBound⟩ := RationalWeightedLightBudget.accepts_loss A w k factor pass
  let d := floor k factor
  let loss := RationalWeightedLightBudget.lossBudget A w d
  have paid : (∑ e, if originalWeight A (clippedTable A w) e ≤ d then 0
      else originalWeight A (clippedTable A w) e) ≤ originalTotal A w * (1-loss) := by
    simpa only [clippedTable_weight, mul_comm] using RationalWeightedLightBudget.retained_sum_paid A w d
  exact valid_rescaled_of_paid A w k factor (hn.trans_le nk) pos loss (min_le_left _ _) paid pathBound

/-- Construct a cut list when the weighted-demand test fits the original
budget. The factor is an input to the executable. -/
def tryWeightedCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    Option (List (Finset (Edge n))) :=
  if RationalWeightedLightBudget.accepts A w k factor then
    some (build A (weightedAdjustment A w k factor) factor k).cuts
  else none

theorem tryWeightedCuts_acceptance (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryWeightedCuts A w k factor).isSome = RationalWeightedLightBudget.accepts A w k factor := by
  unfold tryWeightedCuts
  split
  · rename_i accepted
    simp [accepted]
  · rename_i rejected
    simp [rejected]

theorem tryWeightedCuts_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : tryWeightedCuts A w k factor = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  unfold tryWeightedCuts at result
  split at result
  · rename_i pass
    obtain rfl := Option.some.inj result
    obtain ⟨hn, nk, pos, _⟩ := RationalWeightedLightBudget.accepts_loss A w k factor pass
    exact build_valid_adjustment A w _ k factor hn (hn.trans_le nk) pos exactFactor
      (weightedAdjustment_valid A w k factor pass)
  · contradiction

private theorem weightedAdjustment_numbers (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (hk : 0 < k) (positive : 0 < factor) :
    let q := weightedAdjustment A w k factor
    originalTotal A q ≤ originalTotal A w ∧ lightMass A q factor k ≤ 1/4 ∧
      ∀ e, originalWeight A q e ≤ 2 * originalWeight A w e := by
  let d := floor k factor
  let loss := RationalWeightedLightBudget.lossBudget A w d
  have paid : (∑ e, if originalWeight A (clippedTable A w) e ≤ d then 0
      else originalWeight A (clippedTable A w) e) ≤ originalTotal A w * (1-loss) := by
    simpa only [clippedTable_weight, mul_comm] using RationalWeightedLightBudget.retained_sum_paid A w d
  exact rescaled_numeric_of_paid A w k factor hk positive loss (min_le_left _ _) paid

/-- Check the adjusted distances directly in the high-mass case. Use the
clipped family immediately in the small-mass case. -/
def tryDirectCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    Option (List (Finset (Edge n))) :=
  if 0 < n ∧ n ≤ k ∧ 0 < factor then
    let clipped := clippedTable A w
    if lightMass A clipped factor k ≤ 1/4 then some (build A clipped factor k).cuts
    else
      let adjusted := weightedAdjustment A w k factor
      if preserves A w adjusted then some (build A adjusted factor k).cuts else none
  else none

theorem tryDirectCuts_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : tryDirectCuts A w k factor = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  unfold tryDirectCuts at result
  split at result
  · rename_i sizes
    obtain ⟨hn, nk, positive⟩ := sizes
    have hk := hn.trans_le nk
    dsimp only at result
    split at result
    · rename_i small
      obtain rfl := Option.some.inj result
      exact build_valid_adjustment A w _ k factor hn hk positive exactFactor (valid_clipped A w k factor small)
    · split at result
      · rename_i valid
        obtain rfl := Option.some.inj result
        obtain ⟨total, mass, ratio⟩ := weightedAdjustment_numbers A w k factor hk positive
        have included : demands A w ⊆ demands A (weightedAdjustment A w k factor) :=
          of_decide_eq_true valid
        exact build_valid_adjustment A w _ k factor hn hk positive exactFactor ⟨total, mass, included, ratio⟩
      · contradiction
  · contradiction

/-- A successful weighted certificate always permits the direct construction. -/
theorem tryDirectCuts_of_weighted (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (pass : RationalWeightedLightBudget.accepts A w k factor = true) :
    (tryDirectCuts A w k factor).isSome = true := by
  obtain ⟨hn, nk, pos, _⟩ := RationalWeightedLightBudget.accepts_loss A w k factor pass
  have included : demands A w ⊆ demands A (weightedAdjustment A w k factor) :=
    (weightedAdjustment_valid A w k factor pass).2.2.1
  have check : preserves A w (weightedAdjustment A w k factor) = true :=
    decide_eq_true included
  simp only [tryDirectCuts, hn, nk, pos, true_and, ite_true]
  split <;> rfl

/-- Use a proposed capped rescaling after checking the actual total and all
original threshold demands. The scale is the divisor for retained weights. -/
def tryScaledCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) (scale : ℚ≥0) :
    Option (List (Finset (Edge n))) :=
  if 0 < n ∧ n ≤ k ∧ 0 < factor ∧ (1/2 : ℚ≥0) ≤ scale ∧ scale ≤ 1 then
    let q := rescaledTable A w (floor k factor) scale
    if originalTotal A q ≤ originalTotal A w ∧ preserves A w q = true then
      some (build A q factor k).cuts
    else none
  else none

theorem tryScaledCuts_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ) (scale : ℚ≥0)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : tryScaledCuts A w k factor scale = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  unfold tryScaledCuts at result
  split at result
  · rename_i admissible
    obtain ⟨hn, nk, positive, lower, upper⟩ := admissible
    have hk := hn.trans_le nk
    have scalePos := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le lower
    obtain ⟨_, _, short⟩ := rescale_setup hk positive 0 (by positivity)
    dsimp only at result
    split at result
    · rename_i checked
      obtain ⟨total, pass⟩ := checked
      obtain rfl := Option.some.inj result
      refine build_valid_adjustment A w _ k factor hn hk positive exactFactor
        ⟨total, ?_, of_decide_eq_true pass, rescaledTable_weight_le A w _ _ lower⟩
      rw [rescaledTable_no_light A w k factor scale scalePos upper short]
      positivity
    · contradiction
  · contradiction

def retainedTable (A : Adjacency n) (w : Weights n) (k factor : ℕ) : Weights n :=
  rescaledTable A w (floor k factor) 1

private theorem rescaled_weight_of_retained (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (scale : ℚ≥0) (e : Edge n) :
    originalWeight A (rescaledTable A w (floor k factor) scale) e =
      min 1 (originalWeight A (retainedTable A w k factor) e / scale) := by
  unfold retainedTable
  rw [rescaledTable_weight, rescaledTable_weight]
  split
  · simp
  · have capped : originalWeight A (clippedTable A w) e ≤ 1 := by
      rw [clippedTable_weight]
      exact min_le_left _ _
    rw [div_one, min_eq_right capped]

private theorem rescaled_path_weight (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (scale : ℚ≥0) {s t : Fin n} (p : SimplePath (graph A) s t) :
    p.edgeWeight (weights (rescaledTable A w (floor k factor) scale)) =
      p.edgeWeight (fun e => min 1 (weights (retainedTable A w k factor) e / (scale : ℝ≥0))) := by
  apply Finset.sum_congr rfl
  intro e member
  have adj := p.edge_adj member
  have eq := congrArg (fun a : ℚ≥0 => (a : ℝ≥0)) (rescaled_weight_of_retained A w k factor scale e)
  simpa only [RationalEdgeDecomposition.originalWeight_eq, actualEdgeWeight_of_adj _ _ adj,
    NNRat.cast_min, NNRat.cast_div, NNRat.cast_one] using eq

private theorem rescaled_path_far_iff (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (scale : ℚ≥0) (positive : 0 < scale) {s t : Fin n} (p : SimplePath (graph A) s t) :
    1 ≤ p.edgeWeight (weights (rescaledTable A w (floor k factor) scale)) ↔
      (scale : ℝ≥0) ≤ p.edgeWeight (weights (retainedTable A w k factor)) := by
  have pos : (0 : ℝ≥0) < (scale : ℝ≥0) := by
    simpa only [NNRat.cast_zero] using (NNRat.cast_lt (K := ℝ≥0)).mpr positive
  let normalized := fun e => weights (retainedTable A w k factor) e / (scale : ℝ≥0)
  have sum_div : p.edgeWeight normalized =
      p.edgeWeight (weights (retainedTable A w k factor)) / (scale : ℝ≥0) :=
    (Finset.sum_div ..).symm
  rw [rescaled_path_weight]
  change 1 ≤ p.edgeWeight (fun e => min 1 (normalized e)) ↔ _
  constructor
  · intro far
    have compare : p.edgeWeight (fun e => min 1 (normalized e)) ≤ p.edgeWeight normalized :=
      Finset.sum_le_sum fun _ _ => min_le_right _ _
    have long := far.trans compare
    rw [sum_div, le_div_iff₀ pos, one_mul] at long
    exact long
  · intro far
    apply one_le_clamped_path p normalized
    rwa [sum_div, le_div_iff₀ pos, one_mul]

private theorem le_foldr_min {q : ℚ≥0} (xs : List ℚ≥0) :
    q ≤ xs.foldr min 1 ↔ q ≤ 1 ∧ ∀ x ∈ xs, q ≤ x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨hx, cap, rest⟩
      refine ⟨cap, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact hx
      · exact rest y hy
    · rintro ⟨cap, all⟩
      exact ⟨all x (Or.inl rfl), cap, fun y hy => all y (Or.inr hy)⟩

/-- The largest divisor at most one that can preserve the original demands
after zeroing the light arcs. An unreachable pair gives no additional bound. -/
def maximalScale (A : Adjacency n) (w : Weights n) (k factor : ℕ) : ℚ≥0 :=
  let retained := retainedTable A w k factor
  ((demands A w).map fun e =>
    RationalClippedThresholdDistance.distance A retained e.1 e.2).foldr min 1

theorem maximalScale_le_one (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    maximalScale A w k factor ≤ 1 :=
  ((le_foldr_min _).mp le_rfl).1

theorem preserves_rescaled_iff (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (scale : ℚ≥0) (pos : 0 < scale) (cap : scale ≤ 1) :
    preserves A w (rescaledTable A w (floor k factor) scale) = true ↔
      scale ≤ maximalScale A w k factor := by
  unfold maximalScale
  rw [le_foldr_min, and_iff_right cap]
  change decide (demands A w ⊆ demands A (rescaledTable A w (floor k factor) scale)) = true ↔ _
  rw [decide_eq_true_eq]
  have criterion (e : Edge n) :
      e ∈ demands A (rescaledTable A w (floor k factor) scale) ↔
        scale ≤ RationalClippedThresholdDistance.distance A (retainedTable A w k factor) e.1 e.2 := by
    rw [demands_iff, show e ∈ edgeThresholdDemands (graph A)
      (weights (rescaledTable A w (floor k factor) scale)) ↔
      1 ≤ edgeDistance (graph A) (weights (rescaledTable A w (floor k factor) scale)) e.1 e.2 from Iff.rfl]
    rw [← ENNReal.coe_one, coe_le_edgeDistance_iff,
      RationalClippedThresholdDistance.le_distance_iff A _ _ _ scale cap]
    exact forall_congr' (rescaled_path_far_iff A w k factor scale pos)
  constructor
  · intro included distance mem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    exact (criterion e).mp (included he)
  · intro bound e he
    exact (criterion e).mpr (bound _ (List.mem_map.mpr ⟨e, he, rfl⟩))

private theorem rescaled_total_antitone (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {s t : ℚ≥0} (pos : 0 < s) (le : s ≤ t) :
    originalTotal A (rescaledTable A w (floor k factor) t) ≤
      originalTotal A (rescaledTable A w (floor k factor) s) := by
  unfold originalTotal
  apply Finset.sum_le_sum
  intro e _
  rw [rescaled_weight_of_retained, rescaled_weight_of_retained]
  exact min_le_min_left _ (div_le_div_of_nonneg_left zero_le pos le)

/-- Compute the common divisor with the recorded work for the two binary
distance-table preparations. The surrounding rational operations and cut
construction are outside this charge. -/
def cachedMaximalScaleWithWork (A : Adjacency n) (w : Weights n) (k factor : ℕ) : ℚ≥0 × ℕ :=
  let original := RationalClippedThresholdDistance.prepareRows A w
  let retained := RationalClippedThresholdDistance.prepareRows A (retainedTable A w k factor)
  let D := RationalClippedThresholdDistance.demandsFromRows original.1
  ((D.map fun e => RationalClippedThresholdDistance.read retained.1 e.1 e.2).foldr min 1,
    original.2 + retained.2)

def cachedMaximalScale (A : Adjacency n) (w : Weights n) (k factor : ℕ) : ℚ≥0 :=
  (cachedMaximalScaleWithWork A w k factor).1

theorem cachedMaximalScale_eq (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    cachedMaximalScale A w k factor = maximalScale A w k factor := by
  unfold cachedMaximalScale cachedMaximalScaleWithWork maximalScale
  change ((RationalClippedThresholdDistance.thresholdDemands A w).map fun e =>
    RationalClippedThresholdDistance.read
      (RationalClippedThresholdDistance.rows A (retainedTable A w k factor)) e.1 e.2).foldr min 1 = _
  simp only [RationalClippedThresholdDistance.thresholdDemands_eq, RationalClippedThresholdDistance.read_eq]

theorem cachedMaximalScale_distance_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {originalWidth retainedWidth : ℕ}
    (originalFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) originalWidth)
    (retainedFit : ∀ s t : Fin n,
      BinaryRational.StoredBounded (((retainedTable A w k factor).get s).get t) retainedWidth) :
    (cachedMaximalScaleWithWork A w k factor).2 ≤
      (n * CachedDistanceTable.columnWork n originalWidth + n + 1) +
        (n * CachedDistanceTable.columnWork n retainedWidth + n + 1) :=
  Nat.add_le_add (RationalClippedThresholdDistance.prepareRows_paid A w originalFit)
    (RationalClippedThresholdDistance.prepareRows_paid A (retainedTable A w k factor) retainedFit)

private def binaryScaleOn (A : Adjacency n) (w retainedWeights : Weights n) : ℚ≥0 × ℕ :=
  let original := RationalClippedThresholdDistance.prepareRows A w
  let retained := RationalClippedThresholdDistance.prepareRows A retainedWeights
  let D := RationalClippedThresholdDistance.demandsPrepared original.1
  let selected := RationalClippedThresholdDistance.minimumPrepared retained.1 D.1
  (selected.1, original.2 + retained.2 + D.2 + selected.2)

/-- Prepare both binary tables, test original demands in binary, and
normalize only the selected minimum divisor. -/
def binaryMaximalScaleWithWork (A : Adjacency n) (w : Weights n) (k factor : ℕ) : ℚ≥0 × ℕ :=
  binaryScaleOn A w (retainedTable A w k factor)

theorem binaryMaximalScale_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (binaryMaximalScaleWithWork A w k factor).1 = cachedMaximalScale A w k factor := by
  simp only [binaryMaximalScaleWithWork, binaryScaleOn, cachedMaximalScale, cachedMaximalScaleWithWork,
    RationalClippedThresholdDistance.demandsPrepared_value,
    RationalClippedThresholdDistance.minimumPrepared_value]

/-- Choose the least-cost demand-preserving capped rescaling in the allowed
range, then check the original budget and construct the cut list. -/
def tryAutoScaledCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    Option (List (Finset (Edge n))) :=
  let scale := (binaryMaximalScaleWithWork A w k factor).1
  if 0 < n ∧ n ≤ k ∧ 0 < factor ∧ (1/2 : ℚ≥0) ≤ scale ∧ scale ≤ 1 then
    let q := rescaledTable A w (floor k factor) scale
    if originalTotal A q ≤ originalTotal A w then some (build A q factor k).cuts else none
  else none

/-- Checking the budget at the computed divisor suffices. The adjusted
demands need not be recomputed. -/
theorem tryAutoScaledCuts_eq (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    tryAutoScaledCuts A w k factor = tryScaledCuts A w k factor (maximalScale A w k factor) := by
  unfold tryAutoScaledCuts tryScaledCuts
  dsimp only
  rw [binaryMaximalScale_value, cachedMaximalScale_eq]
  split
  · rename_i admissible
    have positive := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le admissible.2.2.2.1
    have preserved := (preserves_rescaled_iff A w k factor _ positive admissible.2.2.2.2).mpr le_rfl
    simp only [preserved, and_true]
  · rfl

private theorem tryScaledCuts_isSome (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (scale : ℚ≥0) :
    (tryScaledCuts A w k factor scale).isSome = true ↔
      (0 < n ∧ n ≤ k ∧ 0 < factor ∧ (1/2 : ℚ≥0) ≤ scale ∧ scale ≤ 1) ∧
      (originalTotal A (rescaledTable A w (floor k factor) scale) ≤ originalTotal A w ∧
        preserves A w (rescaledTable A w (floor k factor) scale) = true) := by
  unfold tryScaledCuts
  split
  · rename_i admissible
    dsimp only
    split
    · rename_i checked
      exact ⟨fun _ => ⟨admissible, checked⟩, fun _ => rfl⟩
    · rename_i rejected
      exact ⟨fun impossible => by contradiction, fun yes => False.elim (rejected yes.2)⟩
  · rename_i inadmissible
    exact ⟨fun impossible => by contradiction, fun yes => False.elim (inadmissible yes.1)⟩

theorem tryAutoScaledCuts_accepts_iff (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoScaledCuts A w k factor).isSome = true ↔
      ∃ scale, (tryScaledCuts A w k factor scale).isSome = true := by
  rw [tryAutoScaledCuts_eq]
  constructor
  · exact fun yes => ⟨maximalScale A w k factor, yes⟩
  · rintro ⟨scale, yes⟩
    obtain ⟨⟨hn, nk, factorPos, low, high⟩, budget, included⟩ := (tryScaledCuts_isSome A w k factor scale).mp yes
    have pos := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le low
    have le := (preserves_rescaled_iff A w k factor scale pos high).mp included
    have maxHigh := maximalScale_le_one A w k factor
    have maxPos := pos.trans_le le
    apply (tryScaledCuts_isSome A w k factor _).mpr
    exact ⟨⟨hn, nk, factorPos, low.trans le, maxHigh⟩,
      (rescaled_total_antitone A w k factor pos le).trans budget,
      (preserves_rescaled_iff A w k factor _ maxPos maxHigh).mpr le_rfl⟩

theorem tryAutoScaledCuts_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : tryAutoScaledCuts A w k factor = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) :=
  tryScaledCuts_sound A w k factor _ exactFactor
    (tryAutoScaledCuts_eq A w k factor ▸ result)

private theorem canonical_decoded_bounded (q : BinaryRational.Fraction) {width : ℕ}
    (fit : BinaryRational.StoredBounded q width) :
    (RawNonnegativeRational.Code.ofNNRat (BinaryRational.decode q).value).Bounded width := by
  let code := BinaryRational.decode q
  have bound : code.Bounded width :=
    ⟨(BinaryArithmetic.value_lt q.num).le.trans (Nat.pow_le_pow_right (by decide) fit.1),
      (BinaryArithmetic.value_lt q.den).le.trans (Nat.pow_le_pow_right (by decide) fit.2)⟩
  have rational : (code.value : ℚ) = Rat.divInt (code.num : ℤ) (code.den : ℤ) := by
    simp [RawNonnegativeRational.Code.value, Rat.divInt_eq_div]
  have numDivides : code.value.num ∣ code.num := by
    have intDivides : (code.value.num : ℤ) ∣ (code.num : ℤ) := by
      rw [← NNRat.num_coe, rational]
      exact Rat.num_dvd (code.num : ℤ) (b := (code.den : ℤ)) (by exact_mod_cast code.positive_den.ne')
    exact_mod_cast intDivides
  have denDivides : code.value.den ∣ code.den := by
    have intDivides : (code.value.den : ℤ) ∣ (code.den : ℤ) := by
      rw [← NNRat.den_coe, rational]
      exact Rat.den_dvd _ _
    exact_mod_cast intDivides
  refine ⟨?_, (Nat.le_of_dvd code.positive_den denDivides).trans bound.2⟩
  change code.value.num ≤ 2 ^ width
  by_cases zero : code.num = 0
  · simp [(RawNonnegativeRational.Code.value_eq_zero code).mpr zero]
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) numDivides).trans bound.1

private theorem retainedValue_bounded (A : Adjacency n) (w : Weights n) {width : ℕ}
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width)
    (e : Edge n) :
    (RawNonnegativeRational.Code.ofNNRat (min 1 (originalWeight A w e))).Bounded width := by
  have oneBound : (RawNonnegativeRational.Code.ofNNRat (1 : ℚ≥0)).Bounded width := by
    change 1 ≤ 2 ^ width ∧ 1 ≤ 2 ^ width
    have enough : 1 ≤ (2 : ℕ) ^ width := Nat.one_le_pow _ _ (by decide)
    exact ⟨enough,enough⟩
  rcases e with ⟨s,t⟩
  unfold originalWeight
  split
  · by_cases clipped : RationalEdgeDecomposition.weightQ w (s,t) ≤ 1
    · rw [min_eq_right clipped]
      exact canonical_decoded_bounded ((w.get s).get t) (fit s t)
    · rw [min_eq_left (le_of_not_ge clipped)]
      exact oneBound
  · rw [min_eq_right zero_le]
    exact ⟨Nat.zero_le _, oneBound.2⟩

theorem retainedTable_width (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width)
    (s t : Fin n) :
    BinaryRational.StoredBounded (((retainedTable A w k factor).get s).get t) (width+1) := by
  unfold retainedTable rescaledTable weightTable
  simp only [Vector.get_ofFn, div_one, clippedTable_weight]
  apply BinaryRawRational.encode_width
  split
  · exact ⟨Nat.zero_le _, Nat.one_le_pow _ _ (by decide)⟩
  · rw [min_eq_right (min_le_left _ _)]
    exact retainedValue_bounded A w fit (s,t)

theorem cachedMaximalScale_input_width_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    (cachedMaximalScaleWithWork A w k factor).2 ≤
      (n * CachedDistanceTable.columnWork n width + n + 1) +
        (n * CachedDistanceTable.columnWork n (width+1) + n + 1) :=
  cachedMaximalScale_distance_work_le A w k factor fit (retainedTable_width A w k factor fit)

/-- Charge both table preparations, the reached binary threshold tests and
minimum comparisons, and normalization of the selected divisor. -/
theorem binaryMaximalScale_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ) {width : ℕ}
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let inputBits := n*(width+2)+1
    let keptBits := n*(width+3)+1
    (binaryMaximalScaleWithWork A w k factor).2 ≤
      (n * CachedDistanceTable.columnWork n width + n + 1) +
      (n * CachedDistanceTable.columnWork n (width+1) + n + 1) +
      (n*n * (2048 * (inputBits+1)^2 + 7) + 1) +
      (n*n * (2048 * (keptBits+1)^2 + 7) + 1 + MeasuredBinaryRationalDecode.budget keptBits) := by
  dsimp only
  let W := retainedTable A w k factor
  let original := RationalClippedThresholdDistance.prepareRows A w
  let kept := RationalClippedThresholdDistance.prepareRows A W
  let D := RationalClippedThresholdDistance.demandsPrepared original.1
  have originalPaid := RationalClippedThresholdDistance.prepareRows_paid A w fit
  have keptFit := retainedTable_width A w k factor fit
  have keptPaid := RationalClippedThresholdDistance.prepareRows_paid A W keptFit
  have demandPaid := RationalClippedThresholdDistance.demandsPrepared_paid original.1
    (width:=n*(width+2)+1) (by omega)
    (RationalClippedThresholdDistance.preparedRows_width A w fit)
  have minPaid := RationalClippedThresholdDistance.minimumPrepared_paid kept.1 D.1
    (width:=n*(width+3)+1) (by omega)
    (RationalClippedThresholdDistance.preparedRows_width A W keptFit)
  have len := RationalClippedThresholdDistance.demandsPrepared_length_le original.1
  have boundedMin := minPaid.trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _) _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add originalPaid keptPaid) demandPaid) boundedMin

private def retainedCellWithWork (A : Adjacency n) (w : Weights n) (cutoff : BinaryRational.Fraction)
    (s t : Fin n) : BinaryRational.Fraction × ℕ :=
  if A[s.val][t.val] then
    let original := (w.get s).get t
    let clipping := BinaryRational.le original BinaryRational.one
    let clipped := if clipping.1 then original else BinaryRational.one
    let removal := BinaryRational.le clipped cutoff
    if removal.1 then
      (BinaryRational.zero, clipping.2 + removal.2 + 8)
    else
      let reduced := MeasuredBinaryRationalDecode.decode clipped
      let encoded := BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat reduced.1)
      (encoded.1, clipping.2 + removal.2 + reduced.2 + encoded.2 + 8)
  else (BinaryRational.zero, 4)

private theorem encode_zero :
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (0 : ℚ≥0))).1 =
      BinaryRational.zero := by
  rw [BinaryRawRational.encode_eq]
  rfl

private theorem retainedCell_value (A : Adjacency n) (w : Weights n)
    (cutoff : BinaryRational.Fraction) (s t : Fin n) :
    let clipped := min 1 (originalWeight A w (s,t))
    (retainedCellWithWork A w cutoff s t).1 =
      (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
        (if clipped ≤ (BinaryRational.decode cutoff).value then 0 else clipped))).1 := by
  unfold retainedCellWithWork RationalEdgeDecomposition.originalWeight
  dsimp only
  by_cases arc : A[s.val][t.val] = true
  · simp only [arc, ite_true]
    let input := (w.get s).get t
    let clipWord := if (BinaryRational.le input BinaryRational.one).1 then input else BinaryRational.one
    have value : (BinaryRational.decode clipWord).value =
        min 1 (RationalEdgeDecomposition.weightQ w (s,t)) := by
      unfold clipWord
      split
      · rename_i yes
        rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true] at yes
        have le : RationalEdgeDecomposition.weightQ w (s,t) ≤ 1 := by
          change (BinaryRational.decode input).value ≤ _
          exact yes.trans_eq RawNonnegativeRational.Code.value_one
        exact (min_eq_right le).symm
      · rename_i no
        rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
          show (BinaryRational.decode BinaryRational.one).value = 1 from
            RawNonnegativeRational.Code.value_one] at no
        change ¬ RationalEdgeDecomposition.weightQ w (s,t) ≤ 1 at no
        rw [min_eq_left (le_of_not_ge no)]
        exact RawNonnegativeRational.Code.value_one
    change ((if (BinaryRational.le clipWord cutoff).1 then (_, _)
      else (_, _) : BinaryRational.Fraction × ℕ)).1 = _
    by_cases removed : (BinaryRational.le clipWord cutoff).1 = true
    · have le : min 1 (RationalEdgeDecomposition.weightQ w (s,t)) ≤ (BinaryRational.decode cutoff).value := by
        rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, value] at removed
        exact removed
      simp only [removed, le, ite_true, encode_zero]
    · have le : ¬ min 1 (RationalEdgeDecomposition.weightQ w (s,t)) ≤ (BinaryRational.decode cutoff).value := by
        rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, value] at removed
        exact removed
      simp only [removed, Bool.false_eq_true, le, ite_false, MeasuredBinaryRationalDecode.decode_value]
      change (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
        (BinaryRational.decode clipWord).value)).1 = _
      rw [value]
  · simp [arc, encode_zero]

/-- Produce the same retained fraction cells and record the binary clipping,
removal, normalization and re-encoding work. -/
def retainedTableWithWork (A : Adjacency n) (w : Weights n)
    (cutoff : BinaryRational.Fraction) : Weights n × ℕ :=
  let cells := Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n => retainedCellWithWork A w cutoff s t
  (cells.map (·.map Prod.fst), (∑ s : Fin n, ∑ t : Fin n, ((cells.get s).get t).2) + n*n + 1)

theorem retainedTableWithWork_value (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff : BinaryRational.Fraction) (exact : (BinaryRational.decode cutoff).value = floor k factor) :
    (retainedTableWithWork A w cutoff).1 = retainedTable A w k factor := by
  ext s hs t ht
  simp only [retainedTableWithWork, retainedTable, rescaledTable, weightTable, Vector.getElem_map,
    Vector.getElem_ofFn, div_one, clippedTable_weight]
  rw [retainedCell_value, exact]
  split
  · rfl
  · rw [min_eq_right (min_le_left _ _)]

def retainedCellBudget (width : ℕ) : ℕ :=
  2 * (2048 * (width+1)^2) + MeasuredBinaryRationalDecode.budget width +
    40 * (width+2)^2 + 8

private theorem retainedCell_paid (A : Adjacency n) (w : Weights n)
    (cutoff : BinaryRational.Fraction) (s t : Fin n) {width : ℕ}
    (positive : 1 ≤ width) (inputFit : BinaryRational.StoredBounded ((w.get s).get t) width)
    (cutoffFit : BinaryRational.StoredBounded cutoff width) :
    (retainedCellWithWork A w cutoff s t).2 ≤ retainedCellBudget width := by
  unfold retainedCellWithWork
  by_cases arc : A[s.val][t.val] = true
  · simp only [arc, ite_true]
    let input := (w.get s).get t
    let clipped := if (BinaryRational.le input BinaryRational.one).1 then input else BinaryRational.one
    have oneFit : BinaryRational.StoredBounded BinaryRational.one width := ⟨positive, positive⟩
    have clippedFit : BinaryRational.StoredBounded clipped width := by
      unfold clipped
      split
      · exact inputFit
      · exact oneFit
    have clippingPaid := BinaryRational.le_charge inputFit oneFit
    change (BinaryRational.le input BinaryRational.one).2 ≤ _ at clippingPaid
    have removalPaid := BinaryRational.le_charge clippedFit cutoffFit
    have decodePaid := MeasuredBinaryRationalDecode.decode_paid clippedFit
    have reducedFit : (RawNonnegativeRational.Code.ofNNRat
        (MeasuredBinaryRationalDecode.decode clipped).1).Bounded width := by
      rw [MeasuredBinaryRationalDecode.decode_value]
      exact canonical_decoded_bounded clipped clippedFit
    have encodePaid := BinaryRawRational.encode_paid reducedFit
    change ((if (BinaryRational.le clipped cutoff).1 then (_, _)
      else (_, _) : BinaryRational.Fraction × ℕ)).2 ≤ _
    unfold retainedCellBudget
    split
    · change (BinaryRational.le input BinaryRational.one).2 +
        (BinaryRational.le clipped cutoff).2 + 8 ≤ _
      omega
    · change (BinaryRational.le input BinaryRational.one).2 +
        (BinaryRational.le clipped cutoff).2 +
        (MeasuredBinaryRationalDecode.decode clipped).2 +
        (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
          (MeasuredBinaryRationalDecode.decode clipped).1)).2 + 8 ≤ _
      omega
  · simp only [arc, Bool.false_eq_true, ite_false]
    unfold retainedCellBudget
    omega

theorem retainedTableWithWork_paid (A : Adjacency n) (w : Weights n)
    (cutoff : BinaryRational.Fraction) {width : ℕ} (positive : 1 ≤ width)
    (inputFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width)
    (cutoffFit : BinaryRational.StoredBounded cutoff width) :
    (retainedTableWithWork A w cutoff).2 ≤ n*n * (retainedCellBudget width + 1) + 1 := by
  have rows (s : Fin n) :
      (∑ t : Fin n, (retainedCellWithWork A w cutoff s t).2) ≤ n * retainedCellBudget width :=
    (Finset.sum_le_sum (fun t _ => retainedCell_paid A w cutoff s t positive (inputFit s t) cutoffFit)).trans_eq
      (by simp)
  have total :
      (∑ s : Fin n, ∑ t : Fin n, (retainedCellWithWork A w cutoff s t).2) ≤ n*n * retainedCellBudget width :=
    (Finset.sum_le_sum (fun s _ => rows s)).trans_eq (by simp [mul_assoc])
  simp only [retainedTableWithWork, Vector.get_ofFn, Nat.mul_add, Nat.mul_one]
  omega

/-- Include the retained-weight preparation in the recorded divisor work.
The caller supplies the binary cutoff word. -/
def binaryMaximalScaleWithRetentionWork (A : Adjacency n) (w : Weights n)
    (cutoff : BinaryRational.Fraction) : ℚ≥0 × ℕ :=
  let retained := retainedTableWithWork A w cutoff
  let result := binaryScaleOn A w retained.1
  (result.1, retained.2 + result.2)

theorem binaryMaximalScaleWithRetention_value (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff : BinaryRational.Fraction) (exact : (BinaryRational.decode cutoff).value = floor k factor) :
    (binaryMaximalScaleWithRetentionWork A w cutoff).1 = maximalScale A w k factor := by
  unfold binaryMaximalScaleWithRetentionWork
  dsimp only
  rw [retainedTableWithWork_value A w k factor cutoff exact]
  exact (binaryMaximalScale_value A w k factor).trans (cachedMaximalScale_eq A w k factor)

theorem binaryMaximalScaleWithRetention_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff : BinaryRational.Fraction) (exact : (BinaryRational.decode cutoff).value = floor k factor)
    {width : ℕ} (positive : 1 ≤ width)
    (inputFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width)
    (cutoffFit : BinaryRational.StoredBounded cutoff width) :
    (binaryMaximalScaleWithRetentionWork A w cutoff).2 ≤
      (n*n * (retainedCellBudget width + 1) + 1) + (binaryMaximalScaleWithWork A w k factor).2 := by
  unfold binaryMaximalScaleWithRetentionWork binaryMaximalScaleWithWork
  dsimp only
  rw [retainedTableWithWork_value A w k factor cutoff exact]
  exact Nat.add_le_add_right (retainedTableWithWork_paid A w cutoff positive inputFit cutoffFit) _

/-- Construct the cutoff in binary, including the convention of zero for
an inverse of zero. -/
def binaryLightCutoffWithWork (k factor : ℕ) : BinaryRational.Fraction × ℕ :=
  let product := BinaryRawRational.mul (RawNonnegativeRational.Code.ofNat factor)
    (RawNonnegativeRational.Code.ofNat k)
  let scaled := BinaryRawRational.mul (RawNonnegativeRational.Code.ofNat 4) product.1
  let ratio := BinaryRawRational.div RawNonnegativeRational.Code.one scaled.1
  let word := BinaryRawRational.encode ratio.1
  (word.1, product.2 + scaled.2 + ratio.2 + word.2 + 6)

theorem binaryLightCutoff_value (k factor : ℕ) :
    (BinaryRational.decode (binaryLightCutoffWithWork k factor).1).value = floor k factor := by
  simp only [binaryLightCutoffWithWork, BinaryRawRational.encode_value, BinaryRawRational.div_value,
    BinaryRawRational.mul_value, RawNonnegativeRational.Code.value_div,
    RawNonnegativeRational.Code.value_mul, RawNonnegativeRational.Code.value_one,
    RawNonnegativeRational.Code.value_ofNat, floor, mul_assoc, one_div, Nat.cast_ofNat]

def cutoffInputWidth (k factor : ℕ) : ℕ := k.size + factor.size + 2

def binaryLightCutoffBudget (width : ℕ) : ℕ :=
  BinaryRawRational.budget width + BinaryRawRational.budget (2*width) +
    BinaryRawRational.budget (3*width) + 40 * (3*width+2)^2 + 6

theorem binaryLightCutoff_width_and_work (k factor : ℕ) :
    let width := cutoffInputWidth k factor
    BinaryRational.StoredBounded (binaryLightCutoffWithWork k factor).1 (3*width+1) ∧
    (binaryLightCutoffWithWork k factor).2 ≤ binaryLightCutoffBudget width := by
  let width := cutoffInputWidth k factor
  let product := BinaryRawRational.mul (RawNonnegativeRational.Code.ofNat factor)
    (RawNonnegativeRational.Code.ofNat k)
  let scaled := BinaryRawRational.mul (RawNonnegativeRational.Code.ofNat 4) product.1
  let ratio := BinaryRawRational.div RawNonnegativeRational.Code.one scaled.1
  have ofNatBound (m b : ℕ) (le : m ≤ 2^b) : (RawNonnegativeRational.Code.ofNat m).Bounded b :=
    ⟨le, Nat.one_le_pow b 2 (by decide)⟩
  have numBound (m : ℕ) (fits : m.size ≤ width) :
      (RawNonnegativeRational.Code.ofNat m).Bounded width :=
    ofNatBound m width ((Nat.lt_size_self m).le.trans (Nat.pow_le_pow_right (by decide) fits))
  have wFour : (RawNonnegativeRational.Code.ofNat 4).Bounded width := by
    have fourLe : (2 : ℕ)^2 ≤ 2^width :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ width by simp [width, cutoffInputWidth])
    exact ofNatBound 4 width fourLe
  have kBound := numBound k (by dsimp [width, cutoffInputWidth]; omega)
  have factorBound := numBound factor (by dsimp [width, cutoffInputWidth]; omega)
  have pooled : product.1.Bounded (2*width) := by
    simpa only [product, BinaryRawRational.mul_value, two_mul] using
      RawNonnegativeRational.Code.bounded_mul factorBound kBound
  have widened : scaled.1.Bounded (3*width) := by
    have holds := RawNonnegativeRational.Code.bounded_mul wFour pooled
    rw [show width + 2*width = 3*width by omega] at holds
    simpa only [scaled, BinaryRawRational.mul_value] using holds
  have wOne : RawNonnegativeRational.Code.one.Bounded 0 := ⟨le_rfl, le_rfl⟩
  have ratioFit : ratio.1.Bounded (3*width) := by
    simpa only [ratio, BinaryRawRational.div_value, zero_add] using
      RawNonnegativeRational.Code.bounded_div wOne widened
  change BinaryRational.StoredBounded (BinaryRawRational.encode ratio.1).1 (3*width+1) ∧
    product.2 + scaled.2 + ratio.2 + (BinaryRawRational.encode ratio.1).2 + 6 ≤ binaryLightCutoffBudget width
  refine ⟨BinaryRawRational.encode_width ratioFit, ?_⟩
  have productPaid : product.2 ≤ BinaryRawRational.budget width :=
    BinaryRawRational.mul_paid factorBound kBound
  have scaledPaid : scaled.2 ≤ BinaryRawRational.budget (2*width) :=
    BinaryRawRational.mul_paid (RawNonnegativeRational.Code.bounded_mono wFour (by omega)) pooled
  have ratioPaid : ratio.2 ≤ BinaryRawRational.budget (3*width) :=
    BinaryRawRational.div_paid (RawNonnegativeRational.Code.bounded_mono wOne (by omega)) widened
  have encodePaid := BinaryRawRational.encode_paid ratioFit
  unfold binaryLightCutoffBudget
  omega

/-- Include cutoff construction and retained-weight encoding in divisor preparation. -/
def binaryCompleteDivisorWithWork (A : Adjacency n) (w : Weights n) (k factor : ℕ) : ℚ≥0 × ℕ :=
  let cutoff := binaryLightCutoffWithWork k factor
  let prepared := binaryMaximalScaleWithRetentionWork A w cutoff.1
  (prepared.1, cutoff.2 + prepared.2)

set_option maxHeartbeats 600000 in
theorem binaryCompleteDivisor_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (binaryCompleteDivisorWithWork A w k factor).1 = maximalScale A w k factor := by
  unfold binaryCompleteDivisorWithWork
  dsimp only
  apply binaryMaximalScaleWithRetention_value A w k factor
  exact binaryLightCutoff_value k factor

set_option maxHeartbeats 600000 in
theorem binaryCompleteDivisor_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ) {width : ℕ}
    (inputFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let cutoffWidth := cutoffInputWidth k factor
    let common := max width (3*cutoffWidth+1)
    (binaryCompleteDivisorWithWork A w k factor).2 ≤
      binaryLightCutoffBudget cutoffWidth +
        ((n*n * (retainedCellBudget common + 1) + 1) + (binaryMaximalScaleWithWork A w k factor).2) := by
  let cutoffWidth := cutoffInputWidth k factor
  let common := max width (3*cutoffWidth+1)
  have widthLe : width ≤ common := le_max_left _ _
  have cutoffLe : 3*cutoffWidth+1 ≤ common := le_max_right _ _
  have positive : 1 ≤ common := (by omega : 1 ≤ 3*cutoffWidth+1).trans cutoffLe
  obtain ⟨stored, paid⟩ := binaryLightCutoff_width_and_work k factor
  have widenInput (s t : Fin n) : BinaryRational.StoredBounded ((w.get s).get t) common :=
    ⟨(inputFit s t).1.trans widthLe, (inputFit s t).2.trans widthLe⟩
  have widenCutoff : BinaryRational.StoredBounded (binaryLightCutoffWithWork k factor).1 common :=
    ⟨stored.1.trans cutoffLe, stored.2.trans cutoffLe⟩
  let binaryCutoff := (binaryLightCutoffWithWork k factor).1
  have other := binaryMaximalScaleWithRetention_work_le A w k factor binaryCutoff
    (binaryLightCutoff_value k factor) positive widenInput widenCutoff
  change (binaryLightCutoffWithWork k factor).2 +
    (binaryMaximalScaleWithRetentionWork A w binaryCutoff).2 ≤
    binaryLightCutoffBudget cutoffWidth +
      ((n*n * (retainedCellBudget common + 1) + 1) + (binaryMaximalScaleWithWork A w k factor).2)
  exact Nat.add_le_add paid other

private def rescaledCellWithWork (cell denom : BinaryRational.Fraction) : BinaryRational.Fraction × ℕ :=
  let divided := BinaryRational.div cell denom
  let comparison := BinaryRational.le divided.1 BinaryRational.one
  let clipped := if comparison.1 then divided.1 else BinaryRational.one
  let reduced := MeasuredBinaryRationalDecode.decode clipped
  let encoded := BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat reduced.1)
  (encoded.1, divided.2 + comparison.2 + reduced.2 + encoded.2 + 5)

private theorem rescaledCell_value (cell denom : BinaryRational.Fraction) :
    (rescaledCellWithWork cell denom).1 =
      (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
        (min 1 ((BinaryRational.decode cell).value / (BinaryRational.decode denom).value)))).1 := by
  let divided := BinaryRational.div cell denom
  have value : (BinaryRational.decode divided.1).value =
      (BinaryRational.decode cell).value / (BinaryRational.decode denom).value := by
    simp only [divided, BinaryRational.div_decode, RawNonnegativeRational.Code.value_div]
  have oneVal : (BinaryRational.decode BinaryRational.one).value = 1 :=
    RawNonnegativeRational.Code.value_one
  unfold rescaledCellWithWork
  simp only [MeasuredBinaryRationalDecode.decode_value]
  congr 2
  apply congrArg RawNonnegativeRational.Code.ofNNRat
  change (BinaryRational.decode (if (BinaryRational.le divided.1 BinaryRational.one).1 then
      divided.1 else BinaryRational.one)).value = min 1 _
  split
  · rename_i inside
    rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, oneVal] at inside
    rw [← value, min_eq_right inside]
  · rename_i outside
    rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, oneVal] at outside
    rw [← value, min_eq_left (le_of_not_ge outside), oneVal]

/-- Rescale and encode the retained weights using a supplied binary divisor. -/
def rescaleRetainedWithWork (q : Weights n) (denom : BinaryRational.Fraction) : Weights n × ℕ :=
  let cells := Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
    rescaledCellWithWork ((q.get s).get t) denom
  (cells.map (·.map Prod.fst), (∑ s : Fin n, ∑ t : Fin n, ((cells.get s).get t).2) + n*n + 1)

theorem rescaleRetainedWithWork_value (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (divisor : BinaryRational.Fraction) :
    (rescaleRetainedWithWork (retainedTable A w k factor) divisor).1 =
      rescaledTable A w (floor k factor) (BinaryRational.decode divisor).value := by
  ext s hs t ht
  simp only [rescaleRetainedWithWork, Vector.getElem_map, Vector.getElem_ofFn, rescaledCell_value]
  let e : Edge n := (⟨s,hs⟩,⟨t,ht⟩)
  let q := originalWeight A (clippedTable A w) e
  have clipped : q ≤ 1 := by
    change originalWeight A (clippedTable A w) e ≤ 1
    rw [clippedTable_weight]
    exact min_le_left _ _
  have retained : (BinaryRational.decode (((retainedTable A w k factor).get e.1).get e.2)).value =
      if q ≤ floor k factor then 0 else q := by
    unfold retainedTable rescaledTable weightTable
    simp only [Vector.get_ofFn, BinaryRawRational.encode_value, RawNonnegativeRational.Code.value_ofNNRat,
      div_one]
    change (if q ≤ floor k factor then 0 else min 1 q) = _
    rw [min_eq_right clipped]
  change (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
    (min 1 ((BinaryRational.decode (((retainedTable A w k factor).get e.1).get e.2)).value /
      (BinaryRational.decode divisor).value)))).1 = _
  rw [retained]
  unfold rescaledTable weightTable
  simp only [Vector.getElem_ofFn]
  change _ = (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
    (if q ≤ floor k factor then 0 else min 1 (q / (BinaryRational.decode divisor).value)))).1
  split <;> simp

def rescaledCellBudget (width : ℕ) : ℕ :=
  2048 * (width+1)^2 + 2048 * (2*width+2)^2 +
    MeasuredBinaryRationalDecode.budget (2*width+1) + 40 * (2*width+3)^2 + 5

set_option maxHeartbeats 600000 in
private theorem rescaledCell_bounds (cell denom : BinaryRational.Fraction) {width : ℕ}
    (cellFit : BinaryRational.StoredBounded cell width) (denomFit : BinaryRational.StoredBounded denom width) :
    BinaryRational.StoredBounded (rescaledCellWithWork cell denom).1 (2*width+2) ∧
      (rescaledCellWithWork cell denom).2 ≤ rescaledCellBudget width := by
  let divided := BinaryRational.div cell denom
  let clipped := if (BinaryRational.le divided.1 BinaryRational.one).1 then divided.1 else BinaryRational.one
  have dividedFit : BinaryRational.StoredBounded divided.1 (2*width+1) := by
    simpa only [divided, two_mul] using BinaryRational.div_stored_bounded
      (BinaryFractionalRows.stored_raw_bound cellFit) (BinaryFractionalRows.stored_raw_bound denomFit)
  have oneLe : 1 ≤ 2*width+1 := by omega
  have oneFit : BinaryRational.StoredBounded BinaryRational.one (2*width+1) := ⟨oneLe, oneLe⟩
  have clippedFit : BinaryRational.StoredBounded clipped (2*width+1) := by
    unfold clipped
    split
    · exact dividedFit
    · exact oneFit
  have normalizedFit : (RawNonnegativeRational.Code.ofNNRat
      (MeasuredBinaryRationalDecode.decode clipped).1).Bounded (2*width+1) := by
    rw [MeasuredBinaryRationalDecode.decode_value]
    exact canonical_decoded_bounded clipped clippedFit
  have normalizedWidth := BinaryRawRational.encode_width normalizedFit
  change BinaryRational.StoredBounded
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
      (MeasuredBinaryRationalDecode.decode clipped).1)).1 (2*width+2) ∧ _
  refine ⟨normalizedWidth, ?_⟩
  have divisionPaid := BinaryRational.div_charge cellFit denomFit
  have comparePaid := BinaryRational.le_charge dividedFit oneFit
  rw [show 2*width+1+1 = 2*width+2 by omega] at comparePaid
  have decodePaid := MeasuredBinaryRationalDecode.decode_paid clippedFit
  have encodePaid := BinaryRawRational.encode_paid normalizedFit
  change divided.2 + (BinaryRational.le divided.1 BinaryRational.one).2 +
    (MeasuredBinaryRationalDecode.decode clipped).2 +
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
      (MeasuredBinaryRationalDecode.decode clipped).1)).2 + 5 ≤ _
  change divided.2 ≤ _ at divisionPaid
  unfold rescaledCellBudget
  have encodeBound : 2 * width + 1 + 2 = 2 * width + 3 := by omega
  rw [encodeBound] at encodePaid
  omega

theorem rescaleRetainedWithWork_bounds (q : Weights n) (denom : BinaryRational.Fraction) {width : ℕ}
    (inputFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((q.get s).get t) width)
    (denomFit : BinaryRational.StoredBounded denom width) :
    (∀ s t : Fin n, BinaryRational.StoredBounded (((rescaleRetainedWithWork q denom).1.get s).get t)
      (2*width+2)) ∧
    (rescaleRetainedWithWork q denom).2 ≤ n*n * (rescaledCellBudget width + 1) + 1 := by
  have bounds (s t : Fin n) := rescaledCell_bounds ((q.get s).get t) denom (inputFit s t) denomFit
  refine ⟨?_, ?_⟩
  · intro s t
    simpa only [rescaleRetainedWithWork, Vector.get_map, Vector.get_ofFn] using (bounds s t).1
  · have rows (s : Fin n) :
        (∑ t : Fin n, (rescaledCellWithWork ((q.get s).get t) denom).2) ≤ n * rescaledCellBudget width :=
      (Finset.sum_le_sum (fun t _ => (bounds s t).2)).trans_eq (by simp)
    have total :
        (∑ s : Fin n, ∑ t : Fin n, (rescaledCellWithWork ((q.get s).get t) denom).2) ≤
          n*n * rescaledCellBudget width :=
      (Finset.sum_le_sum (fun s _ => rows s)).trans_eq (by simp [mul_assoc])
    simp only [rescaleRetainedWithWork, Vector.get_ofFn, Nat.mul_add, Nat.mul_one]
    omega

/-- Check the transformed budget using the existing measured arc sums. -/
def originalBudgetWithWork (A : Adjacency n) (w q : Weights n) : Bool × ℕ :=
  let original := MeasuredUnitBudgetPreparation.arcMass A w
  let transformed := MeasuredUnitBudgetPreparation.arcMass A q
  let compare := BinaryRational.le transformed.1 original.1
  (compare.1, original.2 + transformed.2 + compare.2 + 3)

theorem originalBudgetWithWork_value (A : Adjacency n) (w q : Weights n) :
    (originalBudgetWithWork A w q).1 = true ↔ originalTotal A q ≤ originalTotal A w := by
  simp only [originalBudgetWithWork, BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
    MeasuredUnitBudgetPreparation.arcMass_value]

theorem originalBudgetWithWork_paid (A : Adjacency n) (w q : Weights n) {width : ℕ}
    (positive : 1 ≤ width)
    (originalFit : ∀ e : Edge n, BinaryRational.StoredBounded w[e.1.val][e.2.val] width)
    (adjustedFit : ∀ e : Edge n, BinaryRational.StoredBounded q[e.1.val][e.2.val] width) :
    (originalBudgetWithWork A w q).2 ≤
      2 * BinaryFractionalRows.sumBound (n*n) width + 2048 * (n*n*(width+1)+2)^2 + 3 := by
  obtain ⟨originalWidth, originalPaid⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A w positive originalFit
  obtain ⟨adjustedWidth, adjustedPaid⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A q positive adjustedFit
  have comparePaid := BinaryRational.le_charge adjustedWidth originalWidth
  rw [show n*n*(width+1)+1+1 = n*n*(width+1)+2 by omega] at comparePaid
  unfold originalBudgetWithWork
  dsimp only
  omega

/-- Prepare the adjusted weights and compare their total against the original
budget. The caller supplies the binary divisor. -/
def rescaleAndBudgetWithWork (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (divisor : BinaryRational.Fraction) : (Weights n × Bool) × ℕ :=
  let cutoff := binaryLightCutoffWithWork k factor
  let retained := retainedTableWithWork A w cutoff.1
  let adjusted := rescaleRetainedWithWork retained.1 divisor
  let checked := originalBudgetWithWork A w adjusted.1
  ((adjusted.1, checked.1), cutoff.2 + retained.2 + adjusted.2 + checked.2)

theorem rescaleAndBudgetWithWork_value (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (divisor : BinaryRational.Fraction) :
    let q := rescaledTable A w (floor k factor) (BinaryRational.decode divisor).value
    let observed := rescaleAndBudgetWithWork A w k factor divisor
    observed.1.1 = q ∧ (observed.1.2 = true ↔ originalTotal A q ≤ originalTotal A w) := by
  unfold rescaleAndBudgetWithWork
  dsimp only
  rw [retainedTableWithWork_value A w k factor _ (binaryLightCutoff_value k factor),
    rescaleRetainedWithWork_value]
  exact ⟨rfl, originalBudgetWithWork_value _ _ _⟩

theorem rescaleAndBudgetWithWork_paid (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (divisor : BinaryRational.Fraction) {width divisorWidth : ℕ}
    (originalFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width)
    (divisorFit : BinaryRational.StoredBounded divisor divisorWidth) :
    let c := cutoffInputWidth k factor
    let tableWidth := max width (3*c+1)
    let rescaleWidth := max (width+1) divisorWidth
    let sumWidth := 2*rescaleWidth+2
    (rescaleAndBudgetWithWork A w k factor divisor).2 ≤
      binaryLightCutoffBudget c + (n*n * (retainedCellBudget tableWidth + 1) + 1) +
        (n*n * (rescaledCellBudget rescaleWidth + 1) + 1) +
        (2 * BinaryFractionalRows.sumBound (n*n) sumWidth + 2048 * (n*n*(sumWidth+1)+2)^2 + 3) := by
  let c := cutoffInputWidth k factor
  let tableWidth := max width (3*c+1)
  let rescaleWidth := max (width+1) divisorWidth
  let sumWidth := 2*rescaleWidth+2
  let cutoff := binaryLightCutoffWithWork k factor
  let retained := retainedTableWithWork A w cutoff.1
  let adjusted := rescaleRetainedWithWork retained.1 divisor
  obtain ⟨cutoffFit, cutoffPaid⟩ := binaryLightCutoff_width_and_work k factor
  have cLe : 3*c+1 ≤ tableWidth := le_max_right _ _
  have tablePositive : 1 ≤ tableWidth := (show 1 ≤ 3*c+1 by omega).trans cLe
  have retainedPaid : retained.2 ≤ n*n * (retainedCellBudget tableWidth + 1) + 1 :=
    retainedTableWithWork_paid A w cutoff.1 tablePositive
      (fun s t => BinaryFractionalWalkBounds.stored_mono (originalFit s t) (le_max_left _ _))
      (BinaryFractionalWalkBounds.stored_mono cutoffFit cLe)
  have keptWidth (s t : Fin n) : BinaryRational.StoredBounded ((retained.1.get s).get t) rescaleWidth := by
    change BinaryRational.StoredBounded (((retainedTableWithWork A w cutoff.1).1.get s).get t) rescaleWidth
    rw [retainedTableWithWork_value A w k factor _ (binaryLightCutoff_value k factor)]
    exact BinaryFractionalWalkBounds.stored_mono (retainedTable_width A w k factor originalFit s t)
      (le_max_left _ _)
  obtain ⟨adjustedFit, adjustedPaid⟩ := rescaleRetainedWithWork_bounds retained.1 divisor keptWidth
    (BinaryFractionalWalkBounds.stored_mono divisorFit (le_max_right _ _))
  have sumFit : width ≤ sumWidth := by
    have h : width+1 ≤ rescaleWidth := le_max_left _ _
    unfold sumWidth
    omega
  have budgetPaid := originalBudgetWithWork_paid A w adjusted.1
    (width:=sumWidth) (show 1 ≤ sumWidth by unfold sumWidth; omega)
    (fun e => BinaryFractionalWalkBounds.stored_mono (originalFit e.1 e.2) sumFit)
    (fun e => adjustedFit e.1 e.2)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cutoffPaid retainedPaid) adjustedPaid) budgetPaid

/-- Select the capped divisor from the two binary distance tables. -/
private def packedScaleOn (A : Adjacency n) (w q : Weights n) : BinaryRational.Fraction × ℕ :=
  let original := RationalClippedThresholdDistance.prepareRows A w
  let retained := RationalClippedThresholdDistance.prepareRows A q
  let demands := RationalClippedThresholdDistance.demandsPrepared original.1
  let chosen := RationalClippedThresholdDistance.minimumPreparedBinary retained.1 demands.1
  (chosen.1, original.2 + retained.2 + demands.2 + chosen.2)

private theorem packedScaleOn_value (A : Adjacency n) (w q : Weights n) :
    (BinaryRational.decode (packedScaleOn A w q).1).value = (binaryScaleOn A w q).1 := by
  simp only [packedScaleOn, binaryScaleOn, RationalClippedThresholdDistance.minimumPreparedBinary_value]

private def packedScaleBudget (n width : ℕ) : ℕ :=
  let originalBits := n*(width+2)+1
  let retainedBits := n*(width+3)+1
  (n * CachedDistanceTable.columnWork n width + n + 1) +
    (n * CachedDistanceTable.columnWork n (width+1) + n + 1) +
    (n*n * (2048 * (originalBits+1)^2 + 7) + 1) +
    (n*n * (2048 * (retainedBits+1)^2 + 7) + 1)

private theorem packedScaleOn_bounds (A : Adjacency n) (w q : Weights n) {width : ℕ}
    (originalFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width)
    (retainedFit : ∀ s t : Fin n, BinaryRational.StoredBounded ((q.get s).get t) (width+1)) :
    BinaryRational.StoredBounded (packedScaleOn A w q).1 (n*(width+3)+1) ∧
      (packedScaleOn A w q).2 ≤ packedScaleBudget n width := by
  let original := RationalClippedThresholdDistance.prepareRows A w
  let retained := RationalClippedThresholdDistance.prepareRows A q
  let demands := RationalClippedThresholdDistance.demandsPrepared original.1
  have originalPaid := RationalClippedThresholdDistance.prepareRows_paid A w originalFit
  have retainedPaid := RationalClippedThresholdDistance.prepareRows_paid A q retainedFit
  have demandsPaid := RationalClippedThresholdDistance.demandsPrepared_paid original.1
    (width:=n*(width+2)+1) (by omega)
    (RationalClippedThresholdDistance.preparedRows_width A w originalFit)
  obtain ⟨selectedFit, selectedPaid⟩ := RationalClippedThresholdDistance.minimumPreparedBinary_bounds
    retained.1 demands.1 (width:=n*(width+3)+1) (by omega)
    (RationalClippedThresholdDistance.preparedRows_width A q retainedFit)
  have count := RationalClippedThresholdDistance.demandsPrepared_length_le original.1
  have minPaid := selectedPaid.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _)
  exact ⟨selectedFit, Nat.add_le_add (Nat.add_le_add (Nat.add_le_add originalPaid retainedPaid)
    demandsPaid) minPaid⟩

/-- Prepare the exact automatic divisor, adjusted table and budget decision.
The retained table is shared by divisor selection and rescaling. -/
def prepareAutoRescaleWithWork (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (BinaryRational.Fraction × Weights n × Bool) × ℕ :=
  let cutoff := binaryLightCutoffWithWork k factor
  let retained := retainedTableWithWork A w cutoff.1
  let chosen := packedScaleOn A w retained.1
  let adjusted := rescaleRetainedWithWork retained.1 chosen.1
  let checked := originalBudgetWithWork A w adjusted.1
  ((chosen.1, adjusted.1, checked.1), cutoff.2 + retained.2 + chosen.2 + adjusted.2 + checked.2)

theorem prepareAutoRescaleWithWork_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    let observed := (prepareAutoRescaleWithWork A w k factor).1
    let scale := maximalScale A w k factor
    let q := rescaledTable A w (floor k factor) scale
    (BinaryRational.decode observed.1).value = scale ∧ observed.2.1 = q ∧
      (observed.2.2 = true ↔ originalTotal A q ≤ originalTotal A w) := by
  unfold prepareAutoRescaleWithWork
  dsimp only
  rw [retainedTableWithWork_value A w k factor _ (binaryLightCutoff_value k factor)]
  have divisor := packedScaleOn_value A w (retainedTable A w k factor)
  change _ = (binaryMaximalScaleWithWork A w k factor).1 at divisor
  rw [binaryMaximalScale_value, cachedMaximalScale_eq] at divisor
  rw [rescaleRetainedWithWork_value, divisor]
  exact ⟨rfl, rfl, originalBudgetWithWork_value _ _ _⟩

set_option maxHeartbeats 600000 in
theorem prepareAutoRescaleWithWork_paid (A : Adjacency n) (w : Weights n) (k factor : ℕ) {width : ℕ}
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let c := cutoffInputWidth k factor
    let tableWidth := max width (3*c+1)
    let divisorWidth := n*(width+3)+1
    let rescaleWidth := max (width+1) divisorWidth
    let sumWidth := 2*rescaleWidth+2
    (prepareAutoRescaleWithWork A w k factor).2 ≤
      binaryLightCutoffBudget c + (n*n * (retainedCellBudget tableWidth + 1) + 1) +
        (n*n * (rescaledCellBudget rescaleWidth + 1) + 1) +
        (2 * BinaryFractionalRows.sumBound (n*n) sumWidth + 2048 * (n*n*(sumWidth+1)+2)^2 + 3) +
        packedScaleBudget n width := by
  let cutoff := binaryLightCutoffWithWork k factor
  let retained := retainedTableWithWork A w cutoff.1
  let chosen := packedScaleOn A w retained.1
  have retainedEq : retained.1 = retainedTable A w k factor :=
    retainedTableWithWork_value A w k factor cutoff.1 (binaryLightCutoff_value k factor)
  have keptFit (s t : Fin n) : BinaryRational.StoredBounded ((retained.1.get s).get t) (width+1) := by
    rw [retainedEq]
    exact retainedTable_width A w k factor fit s t
  obtain ⟨selectedFit, selectedPaid⟩ := packedScaleOn_bounds A w retained.1 fit keptFit
  have otherPaid := rescaleAndBudgetWithWork_paid A w k factor chosen.1 fit selectedFit
  have paid := Nat.add_le_add otherPaid selectedPaid
  exact le_trans (by simp only [prepareAutoRescaleWithWork, rescaleAndBudgetWithWork, cutoff, retained,
    chosen, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; exact le_rfl) paid

private def halfWord : BinaryRational.Fraction := ⟨[true], [false, true], by decide⟩

private def binaryDivisorRange (d : BinaryRational.Fraction) : Bool × ℕ :=
  let lower := BinaryRational.le halfWord d
  let upper := BinaryRational.le d BinaryRational.one
  (lower.1 && upper.1, lower.2 + upper.2 + 3)

private theorem binaryDivisorRange_value (d : BinaryRational.Fraction) :
    (binaryDivisorRange d).1 = true ↔
      (1/2 : ℚ≥0) ≤ (BinaryRational.decode d).value ∧ (BinaryRational.decode d).value ≤ 1 := by
  have halfVal : (BinaryRational.decode halfWord).value = (1/2 : ℚ≥0) := by rfl
  have oneVal : (BinaryRational.decode BinaryRational.one).value = 1 :=
    RawNonnegativeRational.Code.value_one
  simp only [binaryDivisorRange, Bool.and_eq_true, BinaryRational.le_decode,
    RawNonnegativeRational.Code.le_eq_true, halfVal, oneVal]

/-- Use the packed preparation and binary range check to construct the same
optional original-demand cut list. Record the preparation and range fees.
The cut builder has its own cost. -/
def tryAutoScaledCutsPacked (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  if 0 < n ∧ n ≤ k ∧ 0 < factor then
    let prepared := prepareAutoRescaleWithWork A w k factor
    let (divisor, q, withinBudget) := prepared.1
    let admissible := binaryDivisorRange divisor
    (if admissible.1 && withinBudget then some (build A q factor k).cuts else none,
      prepared.2 + admissible.2 + 4)
  else (none, 4)

theorem tryAutoScaledCutsPacked_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoScaledCutsPacked A w k factor).1 = tryAutoScaledCuts A w k factor := by
  have ⟨divisor, table, budget⟩ := prepareAutoRescaleWithWork_value A w k factor
  unfold tryAutoScaledCutsPacked tryAutoScaledCuts
  dsimp only at *
  rw [binaryMaximalScale_value, cachedMaximalScale_eq]
  split
  · rename_i staticAllowed
    simp only [Bool.and_eq_true, binaryDivisorRange_value, divisor, budget, table,
      staticAllowed.1, staticAllowed.2.1, staticAllowed.2.2, true_and]
    by_cases range : (1/2 : ℚ≥0) ≤ maximalScale A w k factor ∧ maximalScale A w k factor ≤ 1
    · simp only [range, true_and, ↓reduceIte]
    · simp only [range, false_and, ↓reduceIte]
  · rename_i staticRejected
    have rejected : ¬ (0 < n ∧ n ≤ k ∧ 0 < factor ∧
        (1/2 : ℚ≥0) ≤ maximalScale A w k factor ∧ maximalScale A w k factor ≤ 1) :=
      fun pass => staticRejected ⟨pass.1, pass.2.1, pass.2.2.1⟩
    simp only [rejected, ↓reduceIte]

theorem tryAutoScaledCutsPacked_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : (tryAutoScaledCutsPacked A w k factor).1 = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) :=
  tryAutoScaledCuts_sound A w k factor exactFactor (tryAutoScaledCutsPacked_value A w k factor ▸ result)

private theorem preparedDivisor_fit (A : Adjacency n) (w : Weights n) (k factor : ℕ) {width : ℕ}
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    BinaryRational.StoredBounded (prepareAutoRescaleWithWork A w k factor).1.1 (n*(width+3)+1) := by
  let cutoff := binaryLightCutoffWithWork k factor
  let retained := retainedTableWithWork A w cutoff.1
  have retainedEq : retained.1 = retainedTable A w k factor :=
    retainedTableWithWork_value A w k factor cutoff.1 (binaryLightCutoff_value k factor)
  have keptFit (s t : Fin n) : BinaryRational.StoredBounded ((retained.1.get s).get t) (width+1) := by
    rw [retainedEq]
    exact retainedTable_width A w k factor fit s t
  exact (packedScaleOn_bounds A w retained.1 fit keptFit).1

private theorem binaryDivisorRange_paid (d : BinaryRational.Fraction) {width : ℕ}
    (positive : 2 ≤ width) (fit : BinaryRational.StoredBounded d width) :
    (binaryDivisorRange d).2 ≤ 4096 * (width+1)^2 + 3 := by
  have h : 1 ≤ width := (show 1 ≤ 2 by decide).trans positive
  have halfFit : BinaryRational.StoredBounded halfWord width := ⟨h, positive⟩
  have oneFit : BinaryRational.StoredBounded BinaryRational.one width := ⟨h, h⟩
  have lower := BinaryRational.le_charge halfFit fit
  have upper := BinaryRational.le_charge fit oneFit
  unfold binaryDivisorRange
  dsimp only
  omega

/-- On every input, the recorded preparation fee is bounded by the previous
ledger plus the two binary comparisons and the modeled guard fee. -/
theorem tryAutoScaledCutsPacked_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ) {width : ℕ}
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    (tryAutoScaledCutsPacked A w k factor).2 ≤
      (prepareAutoRescaleWithWork A w k factor).2 + 4096 * (n*(width+3)+3)^2 + 7 := by
  have divisorFit := preparedDivisor_fit A w k factor fit
  have raised : n*(width+3)+1 ≤ n*(width+3)+2 := by omega
  have paid := binaryDivisorRange_paid (prepareAutoRescaleWithWork A w k factor).1.1
    (width:=n*(width+3)+2) (by omega) (BinaryFractionalWalkBounds.stored_mono divisorFit raised)
  rw [show n*(width+3)+2+1 = n*(width+3)+3 by omega] at paid
  unfold tryAutoScaledCutsPacked
  split
  · let prepared := prepareAutoRescaleWithWork A w k factor
    change prepared.2 + (binaryDivisorRange prepared.1.1).2 + 4 ≤
      prepared.2 + 4096 * (n*(width+3)+3)^2 + 7
    change (binaryDivisorRange prepared.1.1).2 ≤ _ at paid
    omega
  · change 4 ≤ _
    omega

private def acceptedPackedWeights (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    Option (Weights n) × ℕ :=
  if 0 < n ∧ n ≤ k ∧ 0 < factor then
    let prepared := prepareAutoRescaleWithWork A w k factor
    let (divisor, q, withinBudget) := prepared.1
    let admissible := binaryDivisorRange divisor
    (if admissible.1 && withinBudget then some q else none, prepared.2 + admissible.2 + 4)
  else (none, 4)

private theorem acceptedPackedWeights_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    let accepted := acceptedPackedWeights A w k factor
    (accepted.1.map fun q => (build A q factor k).cuts, accepted.2) =
      tryAutoScaledCutsPacked A w k factor := by
  unfold acceptedPackedWeights tryAutoScaledCutsPacked
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- Run the alternative counted corridor selector only after the packed guard
accepts. Carry the earlier preparation fee and report three search counters. -/
def tryAutoCountedCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (Option (List (Finset (Edge n))) × ℕ) × (ℕ × ℕ × ℕ) :=
  let accepted := acceptedPackedWeights A w k factor
  match accepted.1 with
  | none => ((none, accepted.2), 0, 0, 0)
  | some q =>
    let result := CountedLightFamilyBuilder.buildCounted A q factor k
    ((some result.1.cuts, accepted.2), result.2)

theorem tryAutoCountedCuts_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoCountedCuts A w k factor).1 = tryAutoScaledCutsPacked A w k factor := by
  rw [← acceptedPackedWeights_value A w k factor]
  unfold tryAutoCountedCuts
  dsimp only
  split
  · rename_i _ rejected
    simp only [rejected, Option.map_none]
  · rename_i _ q accepted
    simp only [accepted, Option.map_some, CountedLightFamilyBuilder.buildCounted_value]

theorem tryAutoCountedCuts_bounds (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    let observed := (tryAutoCountedCuts A w k factor).2
    observed.2.1 ≤ 2*observed.1 ∧ observed.2.2 ≤ observed.1 := by
  unfold tryAutoCountedCuts
  dsimp only
  split
  · simp
  · rename_i q accepted
    exact (CountedLightFamilyBuilder.buildCounted_bounds A q factor k).2

private def storedPriceParameters (k factor : ℕ) :
    (BinaryRational.Fraction × BinaryRational.Fraction) × ℕ :=
  let rate := BinaryRawRational.mul (RawNonnegativeRational.Code.ofNat 2)
    (RawNonnegativeRational.Code.ofNat factor)
  let denominator := BinaryRawRational.mul (RawNonnegativeRational.Code.ofNat 2)
    (RawNonnegativeRational.Code.ofNat k)
  let time := BinaryRawRational.div RawNonnegativeRational.Code.one denominator.1
  let rateBits := BinaryRawRational.encode rate.1
  let stepBits := BinaryRawRational.encode time.1
  ((rateBits.1, stepBits.1), rate.2 + denominator.2 + time.2 + rateBits.2 + stepBits.2 + 8)

private theorem storedPriceParameters_value (k factor : ℕ) :
    (BinaryRational.decode (storedPriceParameters k factor).1.1).value = 2*(factor : ℚ≥0) ∧
      (BinaryRational.decode (storedPriceParameters k factor).1.2).value = RationalOriginalEdgeFamily.scale k := by
  simp only [storedPriceParameters, BinaryRawRational.encode_value, BinaryRawRational.mul_value,
    BinaryRawRational.div_value, RawNonnegativeRational.Code.value_mul, RawNonnegativeRational.Code.value_div,
    RawNonnegativeRational.Code.value_one, RawNonnegativeRational.Code.value_ofNat,
    RationalOriginalEdgeFamily.scale, Nat.cast_ofNat, one_div, and_self]

def storedPriceParameterBudget (width : ℕ) : ℕ :=
  2 * BinaryRawRational.budget width + BinaryRawRational.budget (2*width) +
    2 * (40*(2*width+2)^2) + 8

theorem storedPriceParameters_bounds (k factor : ℕ) :
    let width := cutoffInputWidth k factor
    let params := storedPriceParameters k factor
    BinaryRational.StoredBounded params.1.1 (2*width+1) ∧
      BinaryRational.StoredBounded params.1.2 (2*width+1) ∧
      params.2 ≤ storedPriceParameterBudget width := by
  let width := cutoffInputWidth k factor
  let two := RawNonnegativeRational.Code.ofNat 2
  let rate := BinaryRawRational.mul two (RawNonnegativeRational.Code.ofNat factor)
  let denominator := BinaryRawRational.mul two (RawNonnegativeRational.Code.ofNat k)
  let time := BinaryRawRational.div RawNonnegativeRational.Code.one denominator.1
  have naturalFit (m : ℕ) (fits : m.size ≤ width) :
      (RawNonnegativeRational.Code.ofNat m).Bounded width :=
    ⟨(Nat.lt_size_self m).le.trans (Nat.pow_le_pow_right (by decide) fits), Nat.one_le_two_pow⟩
  have twoFit : two.Bounded width := naturalFit 2 ((show (2 : ℕ).size ≤ 2 by decide).trans (by dsimp [width, cutoffInputWidth]; omega))
  have factorFit := naturalFit factor (by dsimp [width, cutoffInputWidth]; omega)
  have kFit := naturalFit k (by dsimp [width, cutoffInputWidth]; omega)
  have rateFit : rate.1.Bounded (2*width) := by
    simpa only [rate, BinaryRawRational.mul_value, two_mul] using
      RawNonnegativeRational.Code.bounded_mul twoFit factorFit
  have denomFit : denominator.1.Bounded (2*width) := by
    simpa only [denominator, BinaryRawRational.mul_value, two_mul] using
      RawNonnegativeRational.Code.bounded_mul twoFit kFit
  have oneFit : RawNonnegativeRational.Code.one.Bounded 0 := ⟨le_rfl, le_rfl⟩
  have timeFit : time.1.Bounded (2*width) := by
    simpa only [time, BinaryRawRational.div_value, Nat.zero_add] using
      RawNonnegativeRational.Code.bounded_div oneFit denomFit
  have rateFee : rate.2 ≤ BinaryRawRational.budget width := BinaryRawRational.mul_paid twoFit factorFit
  have denomFee : denominator.2 ≤ BinaryRawRational.budget width := BinaryRawRational.mul_paid twoFit kFit
  have timeFee : time.2 ≤ BinaryRawRational.budget (2*width) :=
    BinaryRawRational.div_paid (RawNonnegativeRational.Code.bounded_mono oneFit (Nat.zero_le _)) denomFit
  have rateBitsFee := BinaryRawRational.encode_paid rateFit
  have timeBitsFee := BinaryRawRational.encode_paid timeFit
  change BinaryRational.StoredBounded (BinaryRawRational.encode rate.1).1 (2*width+1) ∧
    BinaryRational.StoredBounded (BinaryRawRational.encode time.1).1 (2*width+1) ∧
    rate.2 + denominator.2 + time.2 + (BinaryRawRational.encode rate.1).2 +
      (BinaryRawRational.encode time.1).2 + 8 ≤ storedPriceParameterBudget width
  refine ⟨BinaryRawRational.encode_width rateFit, BinaryRawRational.encode_width timeFit, ?_⟩
  unfold storedPriceParameterBudget
  omega

/-- Binary rate and step words used to construct an original-weight family. -/
def priceParameters (k factor : Nat) :
    (BinaryRational.Fraction × BinaryRational.Fraction) × Nat :=
  storedPriceParameters k factor

theorem priceParameters_value (k factor : Nat) :
    (BinaryRational.decode (priceParameters k factor).1.1).value = 2*(factor : ℚ≥0) ∧
      (BinaryRational.decode (priceParameters k factor).1.2).value = RationalOriginalEdgeFamily.scale k :=
  storedPriceParameters_value k factor

theorem priceParameters_paid (k factor : Nat) :
    let width := cutoffInputWidth k factor
    let params := priceParameters k factor
    BinaryRational.StoredBounded params.1.1 (2*width+1) ∧
      BinaryRational.StoredBounded params.1.2 (2*width+1) ∧
      params.2 ≤ storedPriceParameterBudget width :=
  storedPriceParameters_bounds k factor

/-- After the packed guard accepts, construct the same cuts with stored
binary prices. Return the preparation and price-arithmetic fees separately.
The priced corridor oracle is still evaluated over exact rationals. -/
def tryAutoStoredPriceCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (Option (List (Finset (Edge n))) × ℕ) × ℕ :=
  let accepted := acceptedPackedWeights A w k factor
  match accepted.1 with
  | none => ((none, accepted.2), 0)
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    let result := BinaryLightCorridorHistory.buildRaised A q factor k cutoff.1 params.1.1 params.1.2
    ((some result.1.cuts, accepted.2), cutoff.2 + params.2 + result.2)

theorem tryAutoStoredPriceCuts_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoStoredPriceCuts A w k factor).1 = tryAutoScaledCutsPacked A w k factor := by
  rw [← acceptedPackedWeights_value A w k factor]
  unfold tryAutoStoredPriceCuts
  dsimp only
  split
  · rename_i _ rejected
    simp only [rejected, Option.map_none]
  · rename_i _ q accepted
    obtain ⟨rate, step⟩ := storedPriceParameters_value k factor
    rw [BinaryLightCorridorHistory.buildRaised_refines A q factor k _ _ _
      (binaryLightCutoff_value k factor) rate step]
    simp only [accepted, Option.map_some, CountedLightFamilyBuilder.buildCounted_value]

theorem prepareAutoRescaleWithWork_stored (A : Adjacency n) (w : Weights n) (k factor : ℕ) {width : ℕ}
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) (s t : Fin n) :
    BinaryRational.StoredBounded
      ((((prepareAutoRescaleWithWork A w k factor).1.2.1).get s).get t)
      (2 * max (width+1) (n*(width+3)+1)+2) := by
  let cutoff := binaryLightCutoffWithWork k factor
  let retained := retainedTableWithWork A w cutoff.1
  let chosen := packedScaleOn A w retained.1
  have retainedEq : retained.1 = retainedTable A w k factor :=
    retainedTableWithWork_value A w k factor cutoff.1 (binaryLightCutoff_value k factor)
  have keptFit (a b : Fin n) : BinaryRational.StoredBounded ((retained.1.get a).get b) (width+1) := by
    rw [retainedEq]
    exact retainedTable_width A w k factor fit a b
  have divisorFit : BinaryRational.StoredBounded chosen.1 (n*(width+3)+1) :=
    (packedScaleOn_bounds A w retained.1 fit keptFit).1
  exact (rescaleRetainedWithWork_bounds retained.1 chosen.1
    (fun a b => BinaryFractionalWalkBounds.stored_mono (keptFit a b) (le_max_left _ _))
    (BinaryFractionalWalkBounds.stored_mono divisorFit (le_max_right _ _))).1 s t

private theorem acceptedStoredWeight_eq (A : Adjacency n) (w q : Weights n) (k factor : ℕ)
    (accepted : (acceptedPackedWeights A w k factor).1 = some q) :
    q = (prepareAutoRescaleWithWork A w k factor).1.2.1 := by
  unfold acceptedPackedWeights at accepted
  split at accepted
  · dsimp only at accepted
    split at accepted
    · exact (Option.some.inj accepted).symm
    · cases accepted
  · cases accepted

/-- Bound the price arithmetic on the reached adjusted instance. Refusal still
does no price work. The price-oracle evaluation and address costs are separate. -/
theorem tryAutoStoredPriceCuts_price_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let guard := acceptedPackedWeights A w k factor
    let c := cutoffInputWidth k factor
    let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
    (tryAutoStoredPriceCuts A w k factor).2 ≤
      match guard.1 with
      | none => 0
      | some q => binaryLightCutoffBudget c + storedPriceParameterBudget c +
          BinaryLightCorridorHistory.raisedPriceBudget n (horizon A q factor k) storedWidth := by
  let c := cutoffInputWidth k factor
  let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
  have cutLe : 3*c+1 ≤ storedWidth := le_max_right _ _
  have parameterLe : 2*c+1 ≤ storedWidth := le_trans (by omega) cutLe
  have positive : 1 ≤ storedWidth := le_trans (by omega) cutLe
  obtain ⟨cutFit, cutFee⟩ := binaryLightCutoff_width_and_work k factor
  obtain ⟨rateFit, stepFit, paramFee⟩ := storedPriceParameters_bounds k factor
  unfold tryAutoStoredPriceCuts
  dsimp only
  split
  · exact le_rfl
  · rename_i _ q accepted
    have weightEq := acceptedStoredWeight_eq A w q k factor accepted
    have adjustedFit (e : Edge n) : BinaryRational.StoredBounded q[e.1.val][e.2.val] storedWidth := by
      rw [weightEq]
      exact BinaryFractionalWalkBounds.stored_mono
        (prepareAutoRescaleWithWork_stored A w k factor fit e.1 e.2) (le_max_left _ _)
    exact Nat.add_le_add (Nat.add_le_add cutFee paramFee)
      (BinaryLightCorridorHistory.buildRaised_bounds A q factor k _ _ _ positive adjustedFit
        (BinaryFractionalWalkBounds.stored_mono cutFit cutLe)
        (BinaryFractionalWalkBounds.stored_mono rateFit parameterLe)
        (BinaryFractionalWalkBounds.stored_mono stepFit parameterLe))


/-- Execute the guarded cut constructor with binary sums and comparisons at
the reached search nodes. Price work and search calls have separate ledgers. -/
def tryAutoStoredOracleCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    ((Option (List (Finset (Edge n))) × ℕ) × ℕ) × StoredPriceOracleHistory.OracleWork :=
  let accepted := acceptedPackedWeights A w k factor
  match accepted.1 with
  | none => (((none, accepted.2), 0), ⟨0, 0, 0, 0⟩)
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    let result := StoredPriceOracleHistory.buildRaised A q factor k cutoff.1 params.1.1 params.1.2
    (((some result.1.1.cuts, accepted.2), cutoff.2 + params.2 + result.1.2), result.2)

theorem tryAutoStoredOracleCuts_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoStoredOracleCuts A w k factor).1 = tryAutoStoredPriceCuts A w k factor := by
  unfold tryAutoStoredOracleCuts tryAutoStoredPriceCuts
  dsimp only
  split
  · rfl
  · simp only [StoredPriceOracleHistory.buildRaised_value]

theorem tryAutoStoredOracleCuts_oracle_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let guard := acceptedPackedWeights A w k factor
    let c := cutoffInputWidth k factor
    let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
    let work := (tryAutoStoredOracleCuts A w k factor).2
    work.priceUnits ≤ match guard.1 with
      | none => 0
      | some q => work.visits * StoredPriceOracleHistory.corridorBudget n
          (BinaryLightPriceHistory.priceWidth (horizon A q factor k) (3*storedWidth+5)) := by
  let c := cutoffInputWidth k factor
  let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
  have cutLe : 3*c+1 ≤ storedWidth := le_max_right _ _
  have parameterLe : 2*c+1 ≤ storedWidth := le_trans (by omega) cutLe
  have positive : 1 ≤ storedWidth := le_trans (by omega) cutLe
  obtain ⟨cutFit, _⟩ := binaryLightCutoff_width_and_work k factor
  obtain ⟨rateFit, stepFit, _⟩ := storedPriceParameters_bounds k factor
  unfold tryAutoStoredOracleCuts
  dsimp only
  split
  · exact le_rfl
  · rename_i _ q accepted
    have weightEq := acceptedStoredWeight_eq A w q k factor accepted
    have adjustedFit (e : Edge n) : BinaryRational.StoredBounded q[e.1.val][e.2.val] storedWidth := by
      rw [weightEq]
      exact BinaryFractionalWalkBounds.stored_mono
        (prepareAutoRescaleWithWork_stored A w k factor fit e.1 e.2) (le_max_left _ _)
    exact StoredPriceOracleHistory.buildRaised_work_le A q factor k _ _ _ positive adjustedFit
      (BinaryFractionalWalkBounds.stored_mono cutFit cutLe)
      (BinaryFractionalWalkBounds.stored_mono rateFit parameterLe)
      (BinaryFractionalWalkBounds.stored_mono stepFit parameterLe)

theorem tryAutoStoredOracleCuts_calls_le (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    let guard := acceptedPackedWeights A w k factor
    let work := (tryAutoStoredOracleCuts A w k factor).2
    work.visits ≤ (match guard.1 with
      | none => 0
      | some q => horizon A q factor k * StoredPriceOracleHistory.corridorVisitCap
          A (demands A q) (RationalOriginalEdgeFamily.light A q factor k)) ∧
      work.closureChecks ≤ 2 * work.visits ∧ work.priceChecks ≤ work.visits := by
  unfold tryAutoStoredOracleCuts
  dsimp only
  split
  · simp
  · rename_i _ q accepted
    exact StoredPriceOracleHistory.buildRaised_calls_le A q factor k _ _ _


/-- Also record the modeled packed residual, closure and demand lookup work
at each reached feasibility call. Preserve all earlier output and ledgers. -/
def tryAutoStoredPackedClosureCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (((Option (List (Finset (Edge n))) × ℕ) × ℕ) × StoredPriceOracleHistory.OracleWork) × ℕ :=
  let accepted := acceptedPackedWeights A w k factor
  match accepted.1 with
  | none => ((((none, accepted.2), 0), ⟨0, 0, 0, 0⟩), 0)
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    let result := StoredPriceOracleHistory.buildRaisedRecorded A q factor k cutoff.1 params.1.1 params.1.2
    ((((some result.1.1.1.cuts, accepted.2), cutoff.2 + params.2 + result.1.1.2), result.1.2), result.2)

theorem tryAutoStoredPackedClosureCuts_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoStoredPackedClosureCuts A w k factor).1 = tryAutoStoredOracleCuts A w k factor := by
  unfold tryAutoStoredPackedClosureCuts tryAutoStoredOracleCuts
  dsimp only
  split
  · rfl
  · simp only [StoredPriceOracleHistory.buildRaisedRecorded_value]

theorem tryAutoStoredPackedClosureCuts_work_le (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    let guard := acceptedPackedWeights A w k factor
    let result := tryAutoStoredPackedClosureCuts A w k factor
    result.2 ≤ match guard.1 with
      | none => 0
      | some q => result.1.2.closureChecks * StoredCorridorClosure.checkBudget n (demands A q).length := by
  unfold tryAutoStoredPackedClosureCuts
  dsimp only
  split
  · exact le_rfl
  · rename_i _ q accepted
    exact StoredPriceOracleHistory.buildRaisedRecorded_paid A q factor k _ _ _



structure PreparedCutResult (n : ℕ) where
  cuts : Option (List (Finset (Edge n)))
  guardUnits : ℕ
  priceUpdateUnits : ℕ
  search : StoredPriceOracleHistory.OracleWork
  feasibilityUnits : ℕ
  setupUnits : ℕ

def PreparedCutResult.previous (r : PreparedCutResult n) :
    (((Option (List (Finset (Edge n))) × ℕ) × ℕ) × StoredPriceOracleHistory.OracleWork) × ℕ :=
  ((((r.cuts, r.guardUnits), r.priceUpdateUnits), r.search), r.feasibilityUnits)

/-- Charge the reached demand, corridor and horizon preparation once per
accepted input, with the guard, price and closure ledgers available separately. -/
def tryAutoStoredPreparedCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) : PreparedCutResult n :=
  let accepted := acceptedPackedWeights A w k factor
  match accepted.1 with
  | none => ⟨none, accepted.2, 0, ⟨0, 0, 0, 0⟩, 0, 0⟩
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    let ⟨⟨⟨⟨history, priceUpdate⟩, search⟩, closure⟩, setup⟩ :=
      StoredPriceOracleHistory.buildRaisedPrepared A q k factor cutoff.1 params.1.1 params.1.2
    ⟨some history.cuts, accepted.2, cutoff.2 + params.2 + priceUpdate, search, closure, setup⟩

theorem tryAutoStoredPreparedCuts_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoStoredPreparedCuts A w k factor).previous = tryAutoStoredPackedClosureCuts A w k factor := by
  unfold PreparedCutResult.previous tryAutoStoredPreparedCuts tryAutoStoredPackedClosureCuts
  dsimp only
  split
  · rfl
  · simp only [StoredPriceOracleHistory.buildRaisedPrepared_value]

theorem tryAutoStoredPreparedCuts_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : (tryAutoStoredPreparedCuts A w k factor).cuts = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  have observed : (tryAutoStoredPreparedCuts A w k factor).previous.1.1.1.1 = some cuts := result
  rw [tryAutoStoredPreparedCuts_value, tryAutoStoredPackedClosureCuts_value,
    tryAutoStoredOracleCuts_value, tryAutoStoredPriceCuts_value] at observed
  exact tryAutoScaledCutsPacked_sound A w k factor exactFactor observed

theorem tryAutoStoredPreparedCuts_paid (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let guard := acceptedPackedWeights A w k factor
    let adjustedWidth := 2 * max (width+1) (n*(width+3)+1)+2
    (tryAutoStoredPreparedCuts A w k factor).setupUnits ≤ match guard.1 with
      | none => 0
      | some q => StoredPriceOracleHistory.preparationBudget n k factor adjustedWidth (demands A q).length := by
  unfold tryAutoStoredPreparedCuts
  dsimp only
  split
  · exact le_rfl
  · rename_i _ q accepted
    have adjusted := acceptedStoredWeight_eq A w q k factor accepted
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    refine StoredPriceOracleHistory.buildRaisedPrepared_paid A q k factor cutoff.1
      params.1.1 params.1.2 (by omega) ?_
    intro s t
    rw [adjusted]
    exact prepareAutoRescaleWithWork_stored A w k factor fit s t

structure MaskedPreparedCutResult (n : ℕ) where
  cuts : Option (List (Finset (Edge n)))
  guardUnits : ℕ
  setupUnits : ℕ
  updateUnits : ℕ
  searchWork : StoredCorridorMaskedHistory.Work

/-- Preserve the packed gate and postpone cut materialization until all binary
price rounds have finished. The work fields expose the masked traversal. -/
def tryAutoMaskedPreparedCuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) : MaskedPreparedCutResult n :=
  let accepted := acceptedPackedWeights A w k factor
  match accepted.1 with
  | none => ⟨none, accepted.2, 0, 0, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    let built := StoredCorridorMaskedHistory.build A q k factor cutoff.1 params.1.1 params.1.2
    ⟨some built.history.cuts, accepted.2, built.setupUnits,
      cutoff.2 + params.2 + built.updateUnits, built.searchWork⟩

theorem tryAutoMaskedPreparedCuts_refines (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    let masked := tryAutoMaskedPreparedCuts A w k factor
    let previous := tryAutoStoredPreparedCuts A w k factor
    masked.cuts = previous.cuts ∧ masked.guardUnits = previous.guardUnits := by
  unfold tryAutoMaskedPreparedCuts tryAutoStoredPreparedCuts
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · simp [StoredCorridorMaskedHistory.build_refines]

theorem tryAutoMaskedPreparedCuts_sound (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (result : (tryAutoMaskedPreparedCuts A w k factor).cuts = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor k ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  rw [(tryAutoMaskedPreparedCuts_refines A w k factor).1] at result
  exact tryAutoStoredPreparedCuts_sound A w k factor exactFactor result


/-- The reached implementation bounds its five recorded work fields using
the original weight width and exact stored preparation. Refusal has no
reached setup, update, or search work. -/
theorem tryAutoMaskedPreparedCuts_paid (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let output := tryAutoMaskedPreparedCuts A w k factor
    let c := cutoffInputWidth k factor
    let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
    match (acceptedPackedWeights A w k factor).1 with
    | none => output.setupUnits = 0 ∧ output.updateUnits = 0 ∧ output.searchWork = ⟨0, 0, 0, 0, 0, 0⟩
    | some q =>
      let ds := demands A q
      let rounds := horizon A q factor k
      let allowed := RationalExactEdgeOracle.allowedCorridorArcs A ds (RationalOriginalEdgeFamily.light A q factor k)
      output.setupUnits ≤ StoredCorridorMaskedOracle.prepareBudget n storedWidth ds.length allowed.length +
        StoredCorridorHorizon.budget n k factor storedWidth ∧
      output.updateUnits ≤ binaryLightCutoffBudget c + storedPriceParameterBudget c +
        StoredCorridorMaskedBuildWork.updateBudgetFor n storedWidth rounds ∧
      output.searchWork.priceUnits ≤ output.searchWork.visits * StoredCorridorMaskedSearch.priceNodeBudget n
        (BinaryLightPriceHistory.priceWidth rounds (3*storedWidth+5)) ∧
      output.searchWork.closureUnits ≤ output.searchWork.closures *
        StoredCorridorMaskEvaluation.checkBudget n ds.length ∧
      output.searchWork.maskUnits ≤ output.searchWork.visits * StoredCorridorMaskedSearch.maskNodeBudget n := by
  let c := cutoffInputWidth k factor
  let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
  have cutLe : 3*c+1 ≤ storedWidth := le_max_right _ _
  have parameterLe : 2*c+1 ≤ storedWidth := le_trans (by omega) cutLe
  have positive : 1 ≤ storedWidth := le_trans (by omega) cutLe
  obtain ⟨cutFit, cutFee⟩ := binaryLightCutoff_width_and_work k factor
  obtain ⟨rateFit, stepFit, paramFee⟩ := storedPriceParameters_bounds k factor
  cases accepted : (acceptedPackedWeights A w k factor).1 with
  | none => simp [tryAutoMaskedPreparedCuts, accepted]
  | some q =>
    have weightsEq := acceptedStoredWeight_eq A w q k factor accepted
    have adjustedFit (s t : Fin n) : BinaryRational.StoredBounded q[s.val][t.val] storedWidth := by
      rw [weightsEq]
      exact BinaryFractionalWalkBounds.stored_mono
        (prepareAutoRescaleWithWork_stored A w k factor fit s t) (le_max_left _ _)
    obtain ⟨setup, update, searchPrice, closure, mask⟩ :=
      StoredCorridorMaskedBuildWork.build_paid A q k factor _ _ _ positive adjustedFit
        (BinaryFractionalWalkBounds.stored_mono cutFit cutLe)
        (BinaryFractionalWalkBounds.stored_mono rateFit parameterLe)
        (BinaryFractionalWalkBounds.stored_mono stepFit parameterLe)
    simpa only [tryAutoMaskedPreparedCuts, accepted] using
      ⟨setup, Nat.add_le_add (Nat.add_le_add cutFee paramFee) update, searchPrice, closure, mask⟩

theorem tryAutoMaskedPreparedCuts_guard_paid (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    (tryAutoMaskedPreparedCuts A w k factor).guardUnits ≤
      (prepareAutoRescaleWithWork A w k factor).2 + 4096 * (n*(width+3)+3)^2 + 7 := by
  have projection : (tryAutoMaskedPreparedCuts A w k factor).guardUnits =
      (acceptedPackedWeights A w k factor).2 := by
    unfold tryAutoMaskedPreparedCuts
    dsimp only
    split <;> rfl
  rw [projection, congrArg Prod.snd (acceptedPackedWeights_value A w k factor)]
  exact tryAutoScaledCutsPacked_work_le A w k factor fit


structure FlaggedDrawResult (n : ℕ) where
  drawn : Option ((Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape)
  guardUnits : ℕ
  setupUnits : ℕ
  updateUnits : ℕ
  searchWork : StoredCorridorMaskedHistory.Work

private structure FlaggedPreparation (n : ℕ) where
  masks : Option (List (StoredCorridorCutMask.Mask n))
  guardUnits : ℕ
  setupUnits : ℕ
  updateUnits : ℕ
  searchWork : StoredCorridorMaskedHistory.Work

/-- Build the forbidden flags and retain all reached deterministic charges. -/
private def prepareFlaggedDraw (A : Adjacency n) (w : Weights n) (k factor : ℕ) : FlaggedPreparation n :=
  let accepted := acceptedPackedWeights A w k factor
  match accepted.1 with
  | none => ⟨none, accepted.2, 0, 0, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    let built := StoredCorridorFlaggedHistory.build A q k factor cutoff.1 params.1.1 params.1.2
    ⟨some built.history.cuts, accepted.2, built.setupUnits, cutoff.2 + params.2 + built.updateUnits, built.history.searchWork⟩

/-- Draw first and materialize only the selected mask as a finite cut. -/
def tryAutoFlaggedDrawWithWork (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) : FlaggedDrawResult n :=
  let prepared := prepareFlaggedDraw A w k factor
  let drawn := prepared.masks.bind fun masks => StoredCorridorMaskedSelected.drawMasks masks trials tape
  ⟨drawn, prepared.guardUnits, prepared.setupUnits, prepared.updateUnits, prepared.searchWork⟩

def tryAutoFlaggedDraw (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) :
    Option ((Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape) :=
  (tryAutoFlaggedDrawWithWork A w k factor trials tape).drawn

theorem tryAutoFlaggedDraw_refines (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) :
    tryAutoFlaggedDraw A w k factor trials tape =
      (tryAutoMaskedPreparedCuts A w k factor).cuts.bind fun cuts =>
        EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape := by
  cases accepted : (acceptedPackedWeights A w k factor).1 with
  | none =>
    simp only [tryAutoFlaggedDraw, tryAutoFlaggedDrawWithWork, prepareFlaggedDraw,
      tryAutoMaskedPreparedCuts, accepted, Option.bind_none]
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    have drawEq := StoredCorridorFlaggedHistory.draw_eq A q k factor
      cutoff.1 params.1.1 params.1.2 (binaryLightCutoff_value k factor) trials tape
    simpa only [tryAutoFlaggedDraw, tryAutoFlaggedDrawWithWork, prepareFlaggedDraw, tryAutoMaskedPreparedCuts,
      accepted, Option.bind_some] using drawEq

theorem tryAutoFlaggedDrawWithWork_paid (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits)
    {width : ℕ} (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    let output := tryAutoFlaggedDrawWithWork A w k factor trials tape
    let c := cutoffInputWidth k factor
    let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
    match (acceptedPackedWeights A w k factor).1 with
    | none => output.setupUnits = 0 ∧ output.updateUnits = 0 ∧ output.searchWork = ⟨0, 0, 0, 0, 0, 0⟩
    | some q =>
      let ds := demands A q
      let rounds := horizon A q factor k
      let allowed := RationalExactEdgeOracle.allowedCorridorArcs A ds (RationalOriginalEdgeFamily.light A q factor k)
      output.setupUnits ≤ StoredCorridorMaskedOracle.prepareFlaggedBudget n storedWidth ds.length allowed.length +
        StoredCorridorHorizon.budget n k factor storedWidth ∧
      output.updateUnits ≤ binaryLightCutoffBudget c + storedPriceParameterBudget c +
        StoredCorridorMaskedBuildWork.updateBudgetFor n storedWidth rounds ∧
      output.searchWork.priceUnits ≤ output.searchWork.visits * StoredCorridorMaskedSearch.priceNodeBudget n
        (BinaryLightPriceHistory.priceWidth rounds (3*storedWidth+5)) ∧
      output.searchWork.closureUnits ≤ output.searchWork.closures *
        StoredCorridorMaskEvaluation.checkBudget n ds.length ∧
      output.searchWork.maskUnits ≤ output.searchWork.visits * StoredCorridorMaskedSearch.maskNodeBudget n := by
  let c := cutoffInputWidth k factor
  let storedWidth := max (2 * max (width+1) (n*(width+3)+1)+2) (3*c+1)
  have cutLe : 3*c+1 ≤ storedWidth := le_max_right _ _
  have parameterLe : 2*c+1 ≤ storedWidth := le_trans (by omega) cutLe
  have positive : 1 ≤ storedWidth := le_trans (by omega) cutLe
  obtain ⟨cutFit, cutFee⟩ := binaryLightCutoff_width_and_work k factor
  obtain ⟨rateFit, stepFit, paramFee⟩ := storedPriceParameters_bounds k factor
  cases accepted : (acceptedPackedWeights A w k factor).1 with
  | none => simp [tryAutoFlaggedDrawWithWork, prepareFlaggedDraw, accepted]
  | some q =>
    have weightsEq := acceptedStoredWeight_eq A w q k factor accepted
    have adjustedFit (s t : Fin n) : BinaryRational.StoredBounded q[s.val][t.val] storedWidth := by
      rw [weightsEq]
      exact BinaryFractionalWalkBounds.stored_mono
        (prepareAutoRescaleWithWork_stored A w k factor fit s t) (le_max_left _ _)
    obtain ⟨setup, update, searchPrice, closure, mask⟩ :=
      StoredCorridorMaskedBuildWork.buildFlagged_paid A q k factor _ _ _
        (binaryLightCutoff_value k factor) positive adjustedFit
        (BinaryFractionalWalkBounds.stored_mono cutFit cutLe)
        (BinaryFractionalWalkBounds.stored_mono rateFit parameterLe)
        (BinaryFractionalWalkBounds.stored_mono stepFit parameterLe)
    simpa only [tryAutoFlaggedDrawWithWork, prepareFlaggedDraw, accepted] using
      ⟨setup, Nat.add_le_add (Nat.add_le_add cutFee paramFee) update, searchPrice, closure, mask⟩


theorem tryAutoFlaggedDrawWithWork_guard_paid (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) {width : ℕ}
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    (tryAutoFlaggedDrawWithWork A w k factor trials tape).guardUnits ≤
      (prepareAutoRescaleWithWork A w k factor).2 + 4096 * (n*(width+3)+3)^2 + 7 := by
  have same : (tryAutoFlaggedDrawWithWork A w k factor trials tape).guardUnits =
      (tryAutoMaskedPreparedCuts A w k factor).guardUnits := by
    unfold tryAutoFlaggedDrawWithWork prepareFlaggedDraw tryAutoMaskedPreparedCuts
    dsimp only
    split <;> rfl
  rw [same]
  exact tryAutoMaskedPreparedCuts_guard_paid A w k factor fit

/-- Draw first and write only the selected mask as a literal bit word. -/
def tryAutoFlaggedBitDraw (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) : Option StoredCorridorMaskBitDraw.Output :=
  (prepareFlaggedDraw A w k factor).masks.bind fun masks => StoredCorridorMaskBitDraw.draw masks trials tape

theorem tryAutoFlaggedBitDraw_refines (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) :
    (tryAutoFlaggedBitDraw A w k factor trials tape).map (StoredCorridorMaskBitDraw.observe n) =
      tryAutoFlaggedDraw A w k factor trials tape := by
  let masks := (prepareFlaggedDraw A w k factor).masks
  change ((masks.bind fun family => StoredCorridorMaskBitDraw.draw family trials tape).map
    (StoredCorridorMaskBitDraw.observe n)) =
    masks.bind fun family => StoredCorridorMaskedSelected.drawMasks family trials tape
  cases masks with
  | none => rfl
  | some masks => exact StoredCorridorMaskBitDraw.draw_refines masks trials tape

theorem tryAutoFlaggedBitDraw_write_paid (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) {result : StoredCorridorMaskBitDraw.Output}
    (drawn : tryAutoFlaggedBitDraw A w k factor trials tape = some result) :
    result.writeUnits ≤ MeasuredCorridorMaskOutput.budget n := by
  unfold tryAutoFlaggedBitDraw at drawn
  cases known : (prepareFlaggedDraw A w k factor).masks with
  | none => simp [known] at drawn
  | some masks =>
    apply StoredCorridorMaskBitDraw.draw_write_paid masks trials tape
    simpa only [known, Option.bind_some] using drawn


structure FlaggedBitDrawResult where
  drawn : Option StoredCorridorMaskBitDraw.Output
  samplerUnits : ℕ
  familySize : ℕ
  guardUnits : ℕ
  setupUnits : ℕ
  updateUnits : ℕ
  searchWork : StoredCorridorMaskedHistory.Work

/-- Retain the guarded preparation and the sampler's reached work for every tape. -/
def tryAutoFlaggedBitDrawWithWork (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) : FlaggedBitDrawResult :=
  let prepared := prepareFlaggedDraw A w k factor
  let played := match prepared.masks with
  | none => ((none, 0), 0)
  | some masks => (StoredCorridorMaskBitDraw.drawWithWork masks trials tape, masks.length)
  ⟨played.1.1, played.1.2, played.2, prepared.guardUnits, prepared.setupUnits, prepared.updateUnits,
    prepared.searchWork⟩

theorem tryAutoFlaggedBitDrawWithWork_refines (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) :
    (tryAutoFlaggedBitDrawWithWork A w k factor trials tape).drawn =
      tryAutoFlaggedBitDraw A w k factor trials tape := by
  simp only [tryAutoFlaggedBitDrawWithWork, tryAutoFlaggedBitDraw]
  cases (prepareFlaggedDraw A w k factor).masks with
  | none => rfl
  | some masks => exact StoredCorridorMaskBitDraw.drawWithWork_refines masks trials tape

theorem tryAutoFlaggedBitDrawWithWork_paid (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) :
    let output := tryAutoFlaggedBitDrawWithWork A w k factor trials tape
    output.samplerUnits ≤ MeasuredFamilySampler.tapeBudget output.familySize trials.size tape.length := by
  simp only [tryAutoFlaggedBitDrawWithWork]
  cases (prepareFlaggedDraw A w k factor).masks with
  | none => exact Nat.zero_le _
  | some masks => exact StoredCorridorMaskBitDraw.drawWithWork_paid masks trials tape

theorem tryAutoFlaggedBitDrawWithWork_preparation_eq (A : Adjacency n) (w : Weights n)
    (k factor trials : ℕ) (tape : BinaryArithmetic.Bits) :
    let bits := tryAutoFlaggedBitDrawWithWork A w k factor trials tape
    let typed := tryAutoFlaggedDrawWithWork A w k factor trials tape
    (bits.guardUnits, bits.setupUnits, bits.updateUnits, bits.searchWork) =
      (typed.guardUnits, typed.setupUnits, typed.updateUnits, typed.searchWork) := by
  rfl


private theorem prepareFlaggedDraw_cuts (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (prepareFlaggedDraw A w k factor).masks.map (List.map StoredCorridorCutMask.toCut) =
      (tryAutoMaskedPreparedCuts A w k factor).cuts := by
  cases accepted : (acceptedPackedWeights A w k factor).1 with
  | none =>
    simp only [prepareFlaggedDraw, tryAutoMaskedPreparedCuts, accepted, Option.map_none]
  | some q =>
    let cutoff := binaryLightCutoffWithWork k factor
    let params := storedPriceParameters k factor
    have same := StoredCorridorFlaggedHistory.cuts_eq A q k factor cutoff.1 params.1.1 params.1.2
      (binaryLightCutoff_value k factor)
    simp only [prepareFlaggedDraw, tryAutoMaskedPreparedCuts, accepted, Option.map_some]
    simpa only [cutoff, params] using congrArg some same

theorem tryAutoFlaggedBitDrawWithWork_familySize (A : Adjacency n) (w : Weights n) (k factor trials : ℕ)
    (tape : BinaryArithmetic.Bits) :
    (tryAutoFlaggedBitDrawWithWork A w k factor trials tape).familySize =
      ((tryAutoMaskedPreparedCuts A w k factor).cuts.map List.length).getD 0 := by
  rw [← prepareFlaggedDraw_cuts A w k factor]
  simp only [tryAutoFlaggedBitDrawWithWork]
  cases (prepareFlaggedDraw A w k factor).masks with
  | none => rfl
  | some masks => simp only [Option.map_some, Option.getD_some, List.length_map]

/-- Dimensions that fail the guard need no factor query. The full refusal
result and all of its recorded charges are independent of the supplied factor. -/
theorem tryAutoFlaggedBitDrawWithWork_static {k : ℕ} (A : Adjacency n) (w : Weights n)
    (factor trials : ℕ) (tape : BinaryArithmetic.Bits) (refused : ¬ (0 < n ∧ n ≤ k)) :
    tryAutoFlaggedBitDrawWithWork A w k factor trials tape =
      tryAutoFlaggedBitDrawWithWork A w k 0 trials tape := by
  have invalid (f : ℕ) : ¬ (0 < n ∧ n ≤ k ∧ 0 < f) := fun ready => refused ⟨ready.1, ready.2.1⟩
  simp only [tryAutoFlaggedBitDrawWithWork, prepareFlaggedDraw, acceptedPackedWeights,
    ite_eq_right (invalid factor), ite_eq_right (invalid 0)]

/-- Expose the prepared original-order masks before drawing or materializing a cut. -/
def tryAutoFlaggedMasks (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    Option (List (StoredCorridorCutMask.Mask n)) :=
  (prepareFlaggedDraw A w k factor).masks

theorem tryAutoFlaggedMasks_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (tryAutoFlaggedMasks A w k factor).map (List.map StoredCorridorCutMask.toCut) =
      (tryAutoMaskedPreparedCuts A w k factor).cuts :=
  prepareFlaggedDraw_cuts A w k factor

end DirectedFlowCutGap.RationalDemandLightFamily
