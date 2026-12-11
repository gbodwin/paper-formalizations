import DirectedFlowCutGap.RationalResidualGuardedEdgeFamily
import Mathlib.Data.Finset.Prod

/-! Compare the two original-factor certificates using the number of
positive residual arcs. -/
namespace DirectedFlowCutGap.RationalResidualGuardDominance

open scoped NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (modifiedWeight originalTotal)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower useLargeBudget)
open RationalResidualBudgetEdgeFamily (heavy residualTotal)
open RationalResidualGuardedEdgeFamily (useResidualBudget)

def positiveResidual {n : ℕ} (A : Adjacency n) (w : Weights n) (lower : ℕ) :
    Finset (Edge n) :=
  (arcSet A \ heavy A w lower).filter fun e => 0 < modifiedWeight A w e

theorem residualTotal_mul_le_card {n : ℕ} (A : Adjacency n) (w : Weights n) (lower : ℕ) :
    residualTotal A w lower * (lower : ℚ≥0) ≤ ((positiveResidual A w lower).card : ℚ≥0) := by
  have sum_agrees : (∑ e ∈ positiveResidual A w lower, modifiedWeight A w e) =
      residualTotal A w lower := by
    unfold positiveResidual residualTotal
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases positive : 0 < modifiedWeight A w e
    · exact ite_eq_left positive
    · have zero : modifiedWeight A w e = 0 := le_antisymm (le_of_not_gt positive) bot_le
      rw [ite_eq_right positive, zero]
  rw [← sum_agrees, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ positiveResidual A w lower, (1 : ℚ≥0) := by
      apply Finset.sum_le_sum
      intro e member
      obtain ⟨remaining, _⟩ := Finset.mem_filter.mp member
      obtain ⟨arc, unpaid⟩ := Finset.mem_sdiff.mp remaining
      have below : ¬ 1 ≤ (lower : ℚ≥0) * modifiedWeight A w e := by
        intro covered
        exact unpaid (Finset.mem_filter.mpr ⟨arc, covered⟩)
      rw [mul_comm]
      exact le_of_lt (lt_of_not_ge below)
    _ = _ := by simp

theorem useResidualBudget_of_positiveResidual_card {n : ℕ} (A : Adjacency n) (w : Weights n)
    (nonempty : 0 < n) (positive : 0 < certifiedLower A w)
    (paid : ((positiveResidual A w (certifiedLower A w)).card : ℚ≥0) ≤
      originalTotal A w * (certifiedLower A w : ℚ≥0)) :
    useResidualBudget A w = true := by
  apply decide_eq_true
  refine ⟨nonempty, ?_⟩
  have cast_positive : (0 : ℚ≥0) < (certifiedLower A w : ℚ≥0) := by exact_mod_cast positive
  exact (mul_le_mul_iff_left₀ cast_positive).mp
    ((residualTotal_mul_le_card A w (certifiedLower A w)).trans paid)

theorem useResidualBudget_of_useLargeBudget {n : ℕ} (A : Adjacency n) (w : Weights n)
    (noResidualLoops : ∀ v : Fin n, (v, v) ∉ positiveResidual A w (certifiedLower A w))
    (large : useLargeBudget A w = true) :
    useResidualBudget A w = true := by
  obtain ⟨nonempty, positive, paid⟩ := of_decide_eq_true
    (show decide (0 < n ∧ 0 < certifiedLower A w ∧
      ((n * (n - 1) : ℕ) : ℚ≥0) ≤ originalTotal A w * (certifiedLower A w : ℚ≥0)) = true from large)
  apply useResidualBudget_of_positiveResidual_card A w nonempty positive
  have subset : positiveResidual A w (certifiedLower A w) ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    rintro ⟨i, j⟩ member
    apply Finset.mem_offDiag.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro equal
    change i = j at equal
    subst j
    exact noResidualLoops i member
  have card_le : (positiveResidual A w (certifiedLower A w)).card ≤ n * (n - 1) := by
    simpa only [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, Nat.mul_one]
      using Finset.card_le_card subset
  exact (Nat.cast_le.mpr card_le).trans paid

theorem useResidualBudget_of_loopless {n : ℕ} (A : Adjacency n) (w : Weights n)
    (loopless : ∀ v : Fin n, ¬ (graph A).Adj v v)
    (large : useLargeBudget A w = true) :
    useResidualBudget A w = true := by
  apply useResidualBudget_of_useLargeBudget A w _ large
  intro v member
  have arc := (Finset.mem_sdiff.mp (Finset.mem_filter.mp member).1).1
  rw [arcSet_value] at arc
  exact loopless v ((mem_graphEdges _ _).mp arc)

theorem cuts_compact_of_positiveResidual_card {n : ℕ} (A : Adjacency n) (w : Weights n)
    (nonempty : 0 < n) (positive : 0 < certifiedLower A w)
    (paid : ((positiveResidual A w (certifiedLower A w)).card : ℚ≥0) ≤
      originalTotal A w * (certifiedLower A w : ℚ≥0)) :
    (RationalResidualGuardedEdgeFamily.cuts A w).length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) :=
  RationalResidualGuardedEdgeFamily.cuts_compact A w
    (Or.inr (Or.inl (useResidualBudget_of_positiveResidual_card A w nonempty positive paid)))

theorem exists_positiveResidual_loop_of_lateLargeBudget {n : ℕ} (A : Adjacency n) (w : Weights n)
    (residualRefused : useResidualBudget A w = false)
    (large : useLargeBudget A w = true) :
    ∃ v : Fin n, (v, v) ∈ positiveResidual A w (certifiedLower A w) := by
  classical
  by_contra absent
  have accepted := useResidualBudget_of_useLargeBudget A w (fun v member => absent ⟨v, member⟩) large
  rw [residualRefused] at accepted
  contradiction

end DirectedFlowCutGap.RationalResidualGuardDominance
