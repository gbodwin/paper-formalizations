import DirectedFlowCutGap.JointShortList
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily

/-! Check the observed worst frequency against a proved lower bound
on the universal gap. A negative check has a separate, weaker meaning
at that numerical lower bound. -/
namespace DirectedFlowCutGap.JointShortCertificate

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le)
open ShortFamilyOriginalFactor (factor at_constraint_count)
open ShortUniformConstrainedMarginal (constrainedArcs)
open ShortListPrices (freq Witness)
open ShortFamilyBenchmark (target)
open ShortListPlay (rounds)
open TotalDiscountWeights (select at_most_clipped)
open JointShortList (run both Law Valid competitive)
open MinimumListLoss (score score_le covered better_spec)
open ExactFlowCutGap (efg clippedWeight)

variable {n : ℕ}

def check (A : Adjacency n) (w : Weights n) (L : List (Finset (Edge n))) (b : ℕ) : Bool :=
  decide (score (originalWeight A w) L ≤ 8*(b : ℚ≥0))

theorem check_iff (pos : 0 < n) (A : Adjacency n) (w : Weights n) (b : ℕ) :
    check A w (run A w) b = true ↔ Law A w (8*(b : ℝ)) := by
  rw [check,decide_eq_true_eq,← NNRat.cast_le (K:=ℝ),NNRat.cast_mul,
    NNRat.cast_ofNat,NNRat.cast_natCast]
  constructor
  · intro h e
    exact (covered (both pos A w).2.1 e).trans (mul_le_mul_of_nonneg_right h (NNRat.cast_nonneg _))
  · exact fun law => score_le (by positivity) law

theorem missed (pos : 0 < n) {A : Adjacency n} {w : Weights n} {b : ℕ}
    (miss : check A w (run A w) b = false) :
    ¬ ∃ R, Witness (Good A w) (target A w (2*b)) (2*n) R := by
  rintro ⟨R,h⟩
  have law := competitive pos h
  have hit : check A w (run A w) b = true := by
    apply (check_iff pos A w b).mpr
    apply law.mono
    push_cast
    linarith
  simp [miss] at hit

theorem original_of_check (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (hit : check A w (run A w) (certifiedLower A w) = true) :
    Law A w (8*(factor A w : ℝ)) := by
  apply ((check_iff pos A w _).mp hit).mono
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (certifiedLower_le A w)) (by norm_num)

theorem original_of_count (pos : 0 < n) (A : Adjacency n) (w : Weights n)
    (few : (constrainedArcs (graph A) (weights w)).card < 2*n) :
    Law A w (8*(factor A w : ℝ)) := by
  have left := (TotalDiscountList.build_spec pos A w).2.2.2
  have right := (at_constraint_count A w (T:=2*n) (by omega) few).2.2.2.2
  have h : Law A w (min (8*(factor A (select A w) : ℝ)) (8*(factor A w : ℝ))) :=
    better_spec (w:=originalWeight A w) (by positivity) (by positivity) left right
  exact h.mono (min_le_right ..)

def Certified (A : Adjacency n) (w : Weights n) : Prop :=
  (AutomaticDistanceDiscount.choose A w).isSome = true ∨
  check A w (run A w) (certifiedLower A w) = true ∨
  (constrainedArcs (graph A) (weights w)).card < 2*n

theorem guarantee (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    Valid A w (run A w) ∧
    Law A w (8*(efg n (totalEdgeWeight (graph A) (clippedWeight (weights w))) : ℝ)) ∧
    (Certified A w → Law A w (8*(factor A w : ℝ))) := by
  refine ⟨(both pos A w).1,JointShortList.at_budget pos A w (at_most_clipped A w),?_⟩
  rintro (discount | observed | count)
  · exact JointShortList.original_of_search pos discount
  · exact original_of_check pos observed
  · exact original_of_count pos A w count

end DirectedFlowCutGap.JointShortCertificate
