import DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyTape
import DirectedFlowCutGap.WeakDecompositionDyadicBudgets

namespace DirectedFlowCutGap.RationalLargeBudgetEdgeFamily

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg efg_round_atMost preprocessed_total_le_twice efg_doubling_in_stable_dyadic_band)

theorem factor_le_doubled_budget {n : Nat} (hn : 0 < n) (A : Adjacency n) (w : Weights n) :
    factor A w ≤ efg n (2 * totalEdgeWeight (graph A) (weights w)) := by
  unfold factor
  rw [RationalInstanceEdgeFactor.leastSupported_eq]
  apply RationalInstanceEdgeFactor.least_le_of_factor
  rw [processed_value]
  exact efg_round_atMost hn (graph A) _ (preprocessed_total_le_twice (graph A) (weights w))

theorem family_in_stable_dyadic_band {n : Nat} (hn : 0 < n) (A : Adjacency n) (w : Weights n)
    (band : Nat) (lower : (2 : ℝ≥0)^band ≤ totalEdgeWeight (graph A) (weights w))
    (upper : totalEdgeWeight (graph A) (weights w) ≤ (2 : ℝ≥0)^(band + 1))
    (stable : efg n ((2 : ℝ≥0)^(band + 2)) ≤ 2 * efg n ((2 : ℝ≥0)^band)) :
    let cuts := (family A w).cuts
    0 < cuts.length ∧ cuts.length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have bounded := (factor_le_doubled_budget hn A w).trans
    (efg_doubling_in_stable_dyadic_band hn (totalEdgeWeight (graph A) (weights w)) band lower upper stable)
  have casted : (factor A w : ℝ) ≤ 2 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
    exact_mod_cast bounded
  obtain ⟨nonempty, horizon⟩ := family_length A w
  obtain ⟨valid, margins⟩ := family_spec hn A w
  refine ⟨nonempty, horizon, valid, fun e => (margins e).trans ?_⟩
  calc
    _ ≤ (8 * (originalWeight A w e : ℝ)) * (2 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)) :=
      mul_le_mul_of_nonneg_left casted (by positivity)
    _ = _ := by ring

end DirectedFlowCutGap.RationalLargeBudgetEdgeFamily

namespace DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyTape

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalLargeBudgetEdgeFamily (family family_length)
open ExactFlowCutGap (efg)

theorem draw_law_in_stable_dyadic_band {n : Nat} (hn : 0 < n)
    (A : Adjacency n) (w : Weights n) (trials band : Nat)
    (lower : (2 : ℝ≥0)^band ≤ totalEdgeWeight (graph A) (weights w))
    (upper : totalEdgeWeight (graph A) (weights w) ≤ (2 : ℝ≥0)^(band + 1))
    (stable : efg n ((2 : ℝ≥0)^(band + 2)) ≤ 2 * efg n ((2 : ℝ≥0)^band)) :
    let cuts := (family A w).cuts
    let q := trials * FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) :=
  draw_law_from_marginal A w trials _ (RationalLargeBudgetEdgeFamily.family_in_stable_dyadic_band
    hn A w band lower upper stable).2.2.2

end DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyTape
