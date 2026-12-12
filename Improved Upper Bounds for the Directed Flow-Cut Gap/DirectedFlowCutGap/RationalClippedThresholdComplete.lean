import DirectedFlowCutGap.ClippedQuadraticCrossing
import DirectedFlowCutGap.SortedClippedQuadraticTest

/-! Under the original-budget hypotheses, a rational clipping witness
can be replaced by a retained weight tried by the executable guard. -/
namespace DirectedFlowCutGap.SortedClippedQuadraticTest

open scoped BigOperators NNRat
open ClippedQuadraticThreshold (score exists_score_maximizer)

private theorem cast_min_real (x y : ℚ≥0) :
    ((min x y : ℚ≥0) : ℝ) = min (x : ℝ) (y : ℝ) := by
  rcases le_total x y with before | after
  · have same : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast before
    rw [min_eq_left before,min_eq_left same]
  · have same : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast after
    rw [min_eq_right after,min_eq_right same]

theorem test_of_threshold {ι : Type} [DecidableEq ι] (K : Finset ι) (q : ι → ℚ≥0)
    (W : ℚ≥0) (a : ℕ) (unit : 1 ≤ W) (aPositive : 0 < a) (t : ℚ≥0)
    (affordable : let U := ∑ e ∈ K, q e
      U + t ≤ W + 2 * (a : ℚ≥0) * (∑ e ∈ K, q e * min t (q e))) :
    test K q W a = true := by
  rw [test_eq]
  unfold direct
  apply decide_eq_true
  let U := ∑ e ∈ K, q e
  let x (e : ι) := (q e : ℝ)
  let rate : ℝ := 2 * (a : ℝ)
  by_cases fit : U ≤ W
  · exact Or.inl fit
  · right
    have above : W < U := lt_of_not_ge fit
    have live : K.Nonempty := by
      by_contra! empty
      simp [U,empty] at above
    have ux : (U : ℝ) = ∑ e ∈ K, x e := NNRat.cast_sum K q
    have one : (1 : ℝ) ≤ ∑ e ∈ K, x e := by
      rw [← ux]
      exact_mod_cast unit.trans above.le
    have oneA : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aPositive.ne'
    have rateNonnegative : 0 ≤ rate := by dsimp [rate]; positivity
    have sufficient : 1 ≤ rate * (∑ e ∈ K, x e) := by
      calc
        _ ≤ rate * 1 := by dsimp [rate]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left one rateNonnegative
    obtain ⟨e,member,best⟩ := exists_score_maximizer K live x rateNonnegative
      (fun e _ => by dsimp [x]; positivity) sufficient
    have compare (r : ℚ≥0) :
        U + r ≤ W + 2 * (a : ℚ≥0) * (∑ e ∈ K, q e * min r (q e)) ↔
          (U : ℝ) - (W : ℝ) ≤ score K x rate (r : ℝ) := by
      rw [← NNRat.cast_le (K := ℝ)]
      unfold score rate x
      push_cast [cast_min_real]
      constructor <;> intro h <;> linarith
    exact ⟨e,member,(compare (q e)).mpr ((compare t).mp affordable |>.trans (best (t : ℝ)))⟩

end DirectedFlowCutGap.SortedClippedQuadraticTest
