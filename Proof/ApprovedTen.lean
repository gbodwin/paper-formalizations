import LightEFTSpanners.CorrectedLowCompetitionUniform
import LightEFTSpanners.NativeSquareRootOutput
namespace LightEFTSpanners
open NativeWeighted
open scoped NNReal

/-- The source correction E10 applies only to the lower branch.
At order one no positive lower quotient exists under zero division. -/
theorem approved_ten {n f k : ℕ} {eps : ℝ≥0}
    (hf : 0 < f) (hk : 0 < k) (he : 0 < eps) :
    (∀ {m : ℕ} (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0),
      ∃ S : Finset (Fin m), NativeWeighted.IsEFTSpanner G w (inputEdges G) S f
        (nativePaperStretch eps k) ∧
        (NativeWeighted.totalWeight w S : ℝ) ≤
          (1+16*Real.sqrt (f:ℝ)*(9+2048/(eps:ℝ)*(n:ℝ)^((k:ℝ)⁻¹)))*
          (minimumPreserverWeight G w (inputEdges G) (2*f):ℝ)) ∧
    (2 ≤ n → (eps:ℝ) ≤ 1/(k:ℝ) →
      ∃ G : SimpleGraph (Fin n), ∃ W : Sym2 (Fin n) → ℝ,
      (∀e∈G.edgeSet,0<W e) ∧
      (∀H : SimpleGraph (Fin n),
        IsEFTSpanner G H W ((1+(eps:ℝ))*(2*(k:ℝ)-1)) f →
        ∀Q : SimpleGraph (Fin n), IsMinimumFTPreserver G Q W (2*f-1) →
          (n:ℝ)/(96*(f:ℝ)^2*(k:ℝ))≤competitiveLightness H Q W)) := by
  constructor
  · intro m G w
    simpa only [Fintype.card_fin] using exists_native_paper_sqrt G w eps k f he hk hf
  · intro hn hsmall
    exact CorrectedLowCompetition.corrected_theorem10_lower_every_order hn hf hk
      (show 0 < (eps:ℝ) from he) hsmall
end LightEFTSpanners
