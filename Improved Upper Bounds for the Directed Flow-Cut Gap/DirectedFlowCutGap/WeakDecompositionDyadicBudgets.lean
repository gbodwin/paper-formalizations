import DirectedFlowCutGap.WeakDecompositionDoubledBudget
import DirectedFlowCutGap.ExactEdgeFactorBoundaries
import DirectedFlowCutGap.ExactSmallEdgeFactors

/-! Bound the number of dyadic weight bands where the exact factor
can grow by more than a factor of two across two adjacent scales. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal
open WeakDecomposition

private def growthCount (f : Nat → Nat) (bands : Nat) : Nat :=
  ((Finset.range bands).filter fun i => 2 * f i < f (i + 1)).card

private theorem growthCount_bound (f : Nat → Nat) (mono : Monotone f) (positive : 0 < f 0)
    (bands : Nat) : 2 ^ growthCount f bands ≤ f bands := by
  induction bands with
  | zero =>
    have one : 1 ≤ f 0 := by omega
    simpa [growthCount] using one
  | succ bands ih =>
    have rangeStep : Finset.range (bands + 1) = insert bands (Finset.range bands) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    by_cases jump : 2 * f bands < f (bands + 1)
    · have count : growthCount f (bands + 1) = growthCount f bands + 1 := by
        simp [growthCount, rangeStep, Finset.filter_insert, jump]
      rw [count, pow_succ]
      exact (Nat.mul_le_mul_right 2 ih).trans (by omega)
    · have count : growthCount f (bands + 1) = growthCount f bands := by
        simp [growthCount, rangeStep, Finset.filter_insert, jump]
      rw [count]
      exact ih.trans (mono (Nat.le_succ bands))

noncomputable def dyadicFactor (n offset i : Nat) : Nat := efg n ((2 : ℝ≥0) ^ (2 * i + offset))

/-- Among disjoint dyadic bands with a fixed offset, every exceptional
comparison more than doubles the exact factor. -/
theorem dyadic_exception_bound {n : Nat} (enough : 2 ≤ n) (offset bands : Nat) :
    2 ^ ((Finset.range bands).filter fun i => 2 * dyadicFactor n offset i < dyadicFactor n offset (i + 1)).card ≤
      n - 1 := by
  have positive : 0 < n := by omega
  have mono : Monotone (dyadicFactor n offset) := by
    intro i j ij
    apply efg_mono_weight positive
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have first : 0 < dyadicFactor n offset 0 := by
    apply efg_pos_of_big_budget enough
    exact one_le_pow₀ (by norm_num)
  exact (growthCount_bound (dyadicFactor n offset) mono first bands).trans (efg_le_path_length n _)

theorem dyadic_exception_count {n : Nat} (enough : 2 ≤ n) (offset bands : Nat) :
    ((Finset.range bands).filter fun i => 2 * dyadicFactor n offset i < dyadicFactor n offset (i + 1)).card ≤
      (n - 1).log2 :=
  (Nat.le_log2 (by omega : n - 1 ≠ 0)).mpr (dyadic_exception_bound enough offset bands)

theorem dyadic_exception_total_count {n : Nat} (enough : 2 ≤ n) (bands : Nat) :
    ((Finset.range bands).filter fun i =>
      2 * efg n ((2 : ℝ≥0)^i) < efg n ((2 : ℝ≥0)^(i + 2))).card ≤ 2 * (n - 1).log2 := by
  let jumps (offset : Nat) := (Finset.range bands).filter fun i =>
    2 * dyadicFactor n offset i < dyadicFactor n offset (i + 1)
  let exceptional := (Finset.range bands).filter fun i =>
    2 * efg n ((2 : ℝ≥0)^i) < efg n ((2 : ℝ≥0)^(i + 2))
  have inParity : exceptional ⊆ (jumps 0).image (fun i => 2 * i) ∪ (jumps 1).image (fun i => 2 * i + 1) := by
    intro i member
    have belongs : i < bands ∧ 2 * efg n ((2 : ℝ≥0)^i) < efg n ((2 : ℝ≥0)^(i + 2)) := by
      simpa only [exceptional, Finset.mem_filter, Finset.mem_range] using member
    have within : i / 2 ∈ Finset.range bands := Finset.mem_range.mpr (by omega)
    have inJump (offset : Nat) (lower : 2 * (i / 2) + offset = i) : i / 2 ∈ jumps offset := by
      have upper : 2 * (i / 2 + 1) + offset = i + 2 := by omega
      exact Finset.mem_filter.mpr ⟨within, by simpa only [dyadicFactor, lower, upper] using belongs.2⟩
    by_cases even : i % 2 = 0
    · have lower : 2 * (i / 2) = i := by omega
      exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i / 2, inJump 0 (by simpa using lower), lower⟩))
    · have lower : 2 * (i / 2) + 1 = i := by omega
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i / 2, inJump 1 lower, lower⟩))
  have evenCount : (jumps 0).card ≤ (n - 1).log2 := dyadic_exception_count enough 0 bands
  have oddCount : (jumps 1).card ≤ (n - 1).log2 := dyadic_exception_count enough 1 bands
  calc
    exceptional.card ≤ ((jumps 0).image (fun i => 2 * i) ∪ (jumps 1).image (fun i => 2 * i + 1)).card :=
      Finset.card_le_card inParity
    _ ≤ ((jumps 0).image (fun i => 2 * i)).card + ((jumps 1).image (fun i => 2 * i + 1)).card :=
      Finset.card_union_le _ _
    _ ≤ (jumps 0).card + (jumps 1).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ _ := by omega

theorem efg_doubling_in_stable_dyadic_band {n : Nat} (positive : 0 < n) (W : ℝ≥0) (band : Nat)
    (lower : (2 : ℝ≥0)^band ≤ W) (upper : W ≤ (2 : ℝ≥0)^(band + 1))
    (stable : efg n ((2 : ℝ≥0)^(band + 2)) ≤ 2 * efg n ((2 : ℝ≥0)^band)) :
    efg n (2 * W) ≤ 2 * efg n W := by
  have doubled : 2 * W ≤ (2 : ℝ≥0)^(band + 2) := by
    calc
      _ ≤ 2 * (2 : ℝ≥0)^(band + 1) := mul_le_mul_of_nonneg_left upper (by norm_num)
      _ = _ := by rw [pow_succ _ (band + 1), mul_comm]
  exact (efg_mono_weight positive doubled).trans
    (stable.trans (Nat.mul_le_mul_left 2 (efg_mono_weight positive lower)))

/-- A stable dyadic band gives a vertex-count horizon at the exact factor
of the input weight. The condition applies to every graph in the band. -/
theorem edge_uniform_in_stable_dyadic_band {n : Nat} (positive : 0 < n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (band : Nat)
    (lower : (2 : ℝ≥0)^band ≤ totalEdgeWeight G w)
    (upper : totalEdgeWeight G w ≤ (2 : ℝ≥0)^(band + 1))
    (stable : efg n ((2 : ℝ≥0)^(band + 2)) ≤ 2 * efg n ((2 : ℝ≥0)^band)) :
    ∃ T ≤ edgeHorizon n (totalEdgeWeight G w), 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          16 * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ) := by
  have factor := efg_doubling_in_stable_dyadic_band positive (totalEdgeWeight G w) band lower upper stable
  have realFactor : (efg n (2 * totalEdgeWeight G w) : ℝ) ≤ 2 * (efg n (totalEdgeWeight G w) : ℝ) := by
    exact_mod_cast factor
  simpa only [show (8 : ℝ) * 2 = 16 by norm_num] using
    edge_uniform_of_doubling_comparison positive G w 2 realFactor

end DirectedFlowCutGap.ExactFlowCutGap
