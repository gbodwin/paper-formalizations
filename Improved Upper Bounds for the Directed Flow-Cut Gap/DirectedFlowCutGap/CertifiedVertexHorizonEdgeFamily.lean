import DirectedFlowCutGap.CertifiedSmallDimensionEdgeFamily

/-! A singleton does not need to reserve a second part of its marginal
allowance for residual cuts. Spending the full allowance extends the
dimension bound. -/
namespace DirectedFlowCutGap.CertifiedVertexHorizonEdgeFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open RationalCheckedCorridorFamily (lowerFactor)

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let factor := lowerFactor n (originalTotal A w)
  if n-1 ≤ 16 * factor then [RationalFactorTunedResidual.paidEdges A w (2 * factor)]
  else CertifiedSmallDimensionEdgeFamily.cuts A w

theorem cuts_spec {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let factor := lowerFactor n (originalTotal A w)
  let paid := RationalFactorTunedResidual.paidEdges A w (2 * factor)
  unfold cuts
  dsimp only
  split
  · rename_i small
    change n-1 ≤ 16 * factor at small
    refine ⟨by simp, ?_, fun e => ?_⟩
    · intro X member
      rw [List.mem_singleton] at member
      subst X
      apply CertifiedPaidCorridorMask.paidEdges_good_of_size
      omega
    · change ([paid].countP (fun X => decide (e ∈ X)) : ℝ) / ([paid].length : ℝ) ≤ _
      by_cases included : e ∈ paid
      · have threshold : (1 : ℝ) ≤ 8 * (↑(2 * factor) : ℝ) * (originalWeight A w e : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp included).2
        have lower : factor ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
          rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
          exact RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)
        have scaled : (1 : ℝ) ≤ 16 * (originalWeight A w e : ℝ) *
            (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := calc
          1 ≤ 8 * (↑(2 * factor) : ℝ) * (originalWeight A w e : ℝ) := threshold
          _ = 16 * (originalWeight A w e : ℝ) * factor := by push_cast; ring
          _ ≤ _ := by gcongr
        simpa [included] using scaled
      · have nonnegative : (0 : ℝ) ≤ 16 * (originalWeight A w e : ℝ) *
            (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by positivity
        simpa [included] using nonnegative
  · exact CertifiedSmallDimensionEdgeFamily.cuts_spec A w

theorem cuts_singleton_of_above_unit {n : ℕ} (A : Adjacency n) (w : Weights n)
    (dimension : n ≤ 33) (above : 1 < originalTotal A w) : (cuts A w).length = 1 := by
  unfold cuts
  dsimp only
  have small : n-1 ≤ 16 * lowerFactor n (originalTotal A w) := by
    by_cases four : 4 ≤ n
    · simp only [RationalCheckedCorridorFamily.lowerFactor, ite_eq_left (And.intro four above)]
      omega
    · by_cases two : 2 ≤ n
      · have excludes : ¬ (4 ≤ n ∧ 1 < originalTotal A w) := fun ready => four ready.1
        simp only [RationalCheckedCorridorFamily.lowerFactor, ite_eq_right excludes,
          ite_eq_left (And.intro two above.le)]
        omega
      · have zero : n-1 = 0 := by omega
        rw [zero]
        exact Nat.zero_le _
  rw [ite_eq_left small]
  rfl

theorem cuts_short_of_at_most_unit {n : ℕ} (A : Adjacency n) (w : Weights n)
    (atMost : originalTotal A w ≤ 1) : (cuts A w).length ≤ max 1 (2*n) := by
  cases le_iff_lt_or_eq.mp atMost with
  | inl below =>
    unfold cuts
    dsimp only
    split
    · exact le_max_left ..
    · unfold CertifiedSmallDimensionEdgeFamily.cuts
      have succeeds := CertifiedPaidCorridorMask.tryMask_complete_of_small_budget A w below
      rw [← CertifiedPaidCorridorMask.tryMaskFast_value,
        ← show (CertifiedPaidCorridorMask.tryMaskBinary A w).1 =
          (CertifiedPaidCorridorMask.tryMaskFast A w).1 by rw [CertifiedPaidCorridorMask.tryMaskBinary_refines]] at succeeds
      cases selected : (CertifiedPaidCorridorMask.tryMaskBinary A w).1 with
      | none => simp [selected] at succeeds
      | some mask => exact le_max_left ..
  | inr unit =>
    by_cases few : n ≤ 17
    · unfold cuts
      dsimp only
      split
      · exact le_max_left ..
      · exact CertifiedSmallDimensionEdgeFamily.cuts_short A w few
    · unfold cuts
      dsimp only
      split
      · exact le_max_left ..
      · unfold CertifiedSmallDimensionEdgeFamily.cuts
        cases (CertifiedPaidCorridorMask.tryMaskBinary A w).1 with
        | none => exact (RationalOriginalEdgeSampler.cuts_unit A w (by omega) unit).2.trans (le_max_right ..)
        | some mask => exact le_max_left ..

/-- With no sparsity assumption, the short family works at every original
budget up through dimension 33. The at-most-unit result has no dimension cap. -/
theorem cuts_short {n : ℕ} (A : Adjacency n) (w : Weights n) (dimension : n ≤ 33) :
    (cuts A w).length ≤ max 1 (2*n) := by
  by_cases above : 1 < originalTotal A w
  · rw [cuts_singleton_of_above_unit A w dimension above]
    exact le_max_left ..
  · exact cuts_short_of_at_most_unit A w (le_of_not_gt above)

end DirectedFlowCutGap.CertifiedVertexHorizonEdgeFamily
