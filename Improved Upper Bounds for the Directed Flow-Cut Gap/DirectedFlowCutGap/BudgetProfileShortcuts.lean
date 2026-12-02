import DirectedFlowCutGap.MeasuredAdaptiveEdgeWire
import DirectedFlowCutGap.UniversalEdgeBudgetProfile
import DirectedFlowCutGap.ExactFourEdgeFactors
import DirectedFlowCutGap.ExactEdgeFactorVertexCount

/-! Replace budget records that follow from exact low-dimensional theorems
with their literal values. Other records use the existing exhaustive build. -/
namespace DirectedFlowCutGap.BudgetProfileShortcuts

open scoped NNReal NNRat
open RationalStrictBudget (Threshold)
open ExactFlowCutGap (efg)
open UniversalEdgeBudgetProfile (dimensionEntry)

private theorem canonical_nonnegative {n : Nat} (positive : 0 < n) (k : Nat) :
    ∀ t ∈ dimensionEntry n k, 0 ≤ t.value := by
  intro t listed
  by_contra! negative
  have atZero : t.admits ((0 : ℝ≥0) : ℝ) := Or.inl (by
    rw [NNReal.coe_zero]
    exact Rat.cast_lt_zero.mpr negative)
  have impossible := (UniversalEdgeBudgetProfile.dimensionEntry_spec positive k 0).mp
    ⟨t, by simpa using listed, atZero⟩
  rw [ExactFlowCutGap.efg_zero_of_small_budget (by norm_num : (0 : ℝ≥0) < 1)] at impossible
  omega

private theorem dimension_eq {n : Nat} (positive : 0 < n) (k : Nat) (record : Option Threshold)
    (sign : ∀ t ∈ record, 0 ≤ t.value)
    (valid : ∀ W : ℝ≥0, (∃ t, record = some t ∧ t.admits (W : ℝ)) ↔ k < efg n W) :
    dimensionEntry n k = record := by
  apply RationalBudgetProfile.eq_of_admitsRational (canonical_nonnegative positive k) sign
  intro W nonnegative
  let amount : ℚ≥0 := ⟨W, nonnegative⟩
  have castAmount : ((amount : ℝ≥0) : ℝ) = (W : ℝ) := rfl
  apply Bool.eq_iff_iff.mpr
  rw [RationalBudgetProfile.admitsRational_spec, RationalBudgetProfile.admitsRational_spec, ← castAmount]
  exact (UniversalEdgeBudgetProfile.dimensionEntry_spec positive k (amount : ℝ≥0)).trans (valid _).symm

private theorem closed_admits (q : ℚ≥0) (W : ℝ≥0) :
    (∃ t, some (⟨(q : ℚ), true⟩ : Threshold) = some t ∧ t.admits (W : ℝ)) ↔ (q : ℝ≥0) ≤ W := by
  simp only [Option.some.injEq, exists_eq_left', Threshold.admits, true_and]
  rw [← le_iff_lt_or_eq]
  change ((q : ℝ≥0) : ℝ) ≤ (W : ℝ) ↔ (q : ℝ≥0) ≤ W
  exact NNReal.coe_le_coe

theorem first_cutover {n : Nat} (vertices : 2 ≤ n) : dimensionEntry n 0 = some ⟨1,true⟩ := by
  apply dimension_eq (by omega) 0 _ (by
    intro t ht
    have same : (⟨1,true⟩ : Threshold) = t := by simpa using ht
    subst t
    norm_num)
  intro W
  rw [show (1 : ℚ) = ((1 : ℚ≥0) : ℚ) from rfl, closed_admits, NNRat.cast_one]
  constructor
  · exact ExactFlowCutGap.efg_pos_of_big_budget vertices
  · intro h
    by_contra! small
    rw [ExactFlowCutGap.efg_zero_of_small_budget small] at h
    exact Nat.lt_irrefl _ h

theorem second_cutover_three : dimensionEntry 3 1 = some ⟨3/2,true⟩ := by
  apply dimension_eq (by decide) 1 _ (by
    intro t ht
    have same : (⟨3/2,true⟩ : Threshold) = t := by simpa using ht
    subst t
    norm_num)
  intro W
  rw [show (3/2 : ℚ) = ((3/2 : ℚ≥0) : ℚ) by norm_num, closed_admits, NNRat.cast_div]
  norm_num only [NNRat.cast_ofNat]
  constructor
  · intro enough
    rw [ExactFlowCutGap.efg_three_eq_two enough]
    decide
  · intro greater
    by_contra! tooSmall
    have small := ExactFlowCutGap.efg_three_le_one tooSmall
    omega

theorem second_cutover {n : Nat} (vertices : 4 ≤ n) : dimensionEntry n 1 = some ⟨1,false⟩ := by
  apply dimension_eq (by omega) 1 _ (by
    intro t ht
    have same : (⟨1,false⟩ : Threshold) = t := by simpa using ht
    subst t
    norm_num)
  intro W
  have openBudget : (∃ t, some (⟨1,false⟩ : Threshold) = some t ∧ t.admits (W : ℝ)) ↔
      (1 : ℝ≥0) < W := by
    simp only [Option.some.injEq, exists_eq_left', Threshold.admits, Bool.false_eq_true, false_and, or_false, Rat.cast_one]
    rw [← NNReal.coe_one]
    exact NNReal.coe_lt_coe
  rw [openBudget]
  constructor
  · intro above
    have two := (ExactFlowCutGap.two_le_efg_four_of_one_lt above).trans
      (ExactFlowCutGap.efg_mono_vertex_count vertices W)
    omega
  · intro greater
    by_contra! bounded
    have one := (ExactFlowCutGap.efg_mono_weight (by omega : 0 < n) bounded).trans
      (ExactFlowCutGap.efg_one_budget_le_one n)
    omega

theorem no_third_cutover_four {k : Nat} (bound : 2 ≤ k) : dimensionEntry 4 k = none := by
  apply dimension_eq (by decide) k none (by simp)
  intro W
  have cap := (ExactFlowCutGap.efg_four_le_two W).trans bound
  simp [not_lt_of_ge cap]

def entry (n k : Nat) : Option Threshold :=
  if 2 ≤ n ∧ k = 0 then some ⟨1,true⟩
  else if n = 3 ∧ k = 1 then some ⟨3/2,true⟩
  else if 4 ≤ n ∧ k = 1 then some ⟨1,false⟩
  else if n = 4 ∧ 2 ≤ k then none
  else dimensionEntry n k

theorem entry_value (n k : Nat) : entry n k = dimensionEntry n k := by
  unfold entry
  split
  · rename_i first
    rw [first.2, first_cutover first.1]
  split
  · rename_i three
    rw [three.1, three.2, second_cutover_three]
  split
  · rename_i high
    rw [high.2, second_cutover high.1]
  split
  · rename_i four
    rw [four.1, no_third_cutover_four four.2]
  · rfl

def build (n : Nat) : Vector (Option Threshold) (n - 1) :=
  Vector.ofFn fun i => entry n i.val

theorem build_eq (n : Nat) : build n = UniversalEdgeBudgetProfile.build n := by
  ext i hi
  simp only [build, UniversalEdgeBudgetProfile.build, Vector.getElem_ofFn, entry_value]

/-- Use the exact generated profile in the measured original-input entry. -/
def draw (source : BinaryArithmetic.Bits) (trials : Nat) (tape : BinaryArithmetic.Bits) :
    Option (Σ n, RationalGuardedLargeBudgetEdgeWire.Draw n) × Nat :=
  MeasuredAdaptiveEdgeWire.draw (fun n => MeasuredEdgeBudgetLookup.pack (build n)) source trials tape

theorem draw_value (source : BinaryArithmetic.Bits) (trials : Nat) (tape : BinaryArithmetic.Bits) :
    (draw source trials tape).1 =
      RationalAdaptiveEdgeWire.draw UniversalEdgeBudgetProfile.build source trials tape := by
  simpa only [draw, build_eq] using
    MeasuredAdaptiveEdgeWire.draw_value UniversalEdgeBudgetProfile.build source trials tape

theorem draw_control_paid {source : BinaryArithmetic.Bits} {n : Nat}
    {A : BinaryFractionalWalkOracle.Adjacency n} {w : RationalEdgeThresholds.Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : Nat) (tape : BinaryArithmetic.Bits) :
    (draw source trials tape).2 ≤ MeasuredRescaleWire.unpackBudget n source.length +
      MeasuredAdaptiveEdgeWire.controlBudget n source.length (RationalEdgeBudgetThreshold.thresholdBits n) := by
  simpa only [draw, build_eq] using MeasuredAdaptiveEdgeWire.draw_control_paid decoded trials tape

end DirectedFlowCutGap.BudgetProfileShortcuts
