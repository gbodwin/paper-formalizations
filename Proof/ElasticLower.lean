import LightEFTSpanners.CorrectedLowCompetitionUniform

/-! A proposed coefficient with explicit epsilon dependence. -/
namespace LightEFTSpanners.CorrectedLowCompetition
open SimpleGraph LightSpanners

theorem theorem10_all_epsilon {n f k : ℕ} {eps : ℝ}
    (hn : 2≤n) (hf : 1≤f) (hk : 1≤k) (heps : 0<eps) :
    ∃ G : SimpleGraph (Fin n), ∃ W : Sym2 (Fin n) → ℝ,
      (∀e∈G.edgeSet,0<W e) ∧
      (∀H : SimpleGraph (Fin n),
        IsEFTSpanner G H W ((1+eps)*(2*(k:ℝ)-1)) f →
        ∀Q : SimpleGraph (Fin n), IsMinimumFTPreserver G Q W (2*f-1) →
          (n:ℝ)/(32*(f:ℝ)^2*((1+eps)*(2*(k:ℝ)-1)))≤competitiveLightness H Q W) := by
  apply corrected_low_competition_real_every_order hn hf le_rfl
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

end LightEFTSpanners.CorrectedLowCompetition
