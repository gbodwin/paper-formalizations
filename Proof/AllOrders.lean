import LightEFTSpanners.CorrectedCloudPaddingLowerBound

namespace LightEFTSpanners.CorrectedCloud
open SimpleGraph Finset LightSpanners
attribute [local instance] Classical.propDecidable

/-- The zero convention of lightnessSpectrum gives a literal all-order wrapper. -/
theorem small_extremal {m : ℕ} (hm : m < 2) (b : ℝ) : extremalLightness m b ≤ 0 := by
  apply csSup_le (show (lightnessSpectrum m b).Nonempty from ⟨0, Or.inl rfl⟩)
  rintro x (rfl | ⟨_,_,_,h,_⟩)
  · exact le_rfl
  · omega

theorem lambda_all_orders {c t : ℝ} {f n : ℕ}
    (hc : 2≤c) (hf : 1≤f) (ht : 1≤t) :
    ∃ G : SimpleGraph (Fin n), ∃ W : Sym2 (Fin n) → ℝ,
      (∀e∈G.edgeSet,0<W e) ∧
      (∀H : SimpleGraph (Fin n), IsEFTSpanner G H W t f →
        ∀Q : SimpleGraph (Fin n), IsMinimumFTPreserver G Q W ⌊c*(f:ℝ)⌋₊ →
          extremalLightness ⌊(n:ℝ)/(c*(f:ℝ))⌋₊ (t+1)/(4*c) ≤
            competitiveLightness H Q W) := by
  by_cases hn : 2*cloudSize c f ≤ n
  · exact corrected_theorem34_every_order hc hf ht hn
  have hp := two_le_cloudSize hc hf
  have hm : ⌊(n:ℝ)/(c*(f:ℝ))⌋₊ < 2 :=
    lt_of_le_of_lt (scaled_order_le_quotient hc hf n)
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < cloudSize c f)).mpr (lt_of_not_ge hn))
  refine ⟨⊥,fun _ => 1,fun _ _ => zero_lt_one,?_⟩
  intro H hs Q hQ
  have e : H = ⊥ := le_bot_iff.mp hs.1
  have z : competitiveLightness H Q (fun _ => 1) = 0 := by
    simp [e,competitiveLightness,totalWeight]
  rw [z]
  exact div_nonpos_of_nonpos_of_nonneg (small_extremal hm _) (by positivity)

theorem intro_lambda_all_orders {c eps : ℝ} {f n k : ℕ}
    (hc : 2≤c) (hf : 1≤f) (hk : 1≤k) (he : 0<eps) :
    let t := (1+eps)*(2*(k:ℝ)-1)
    ∃ G : SimpleGraph (Fin n), ∃ W : Sym2 (Fin n) → ℝ,
      (∀e∈G.edgeSet,0<W e) ∧
      (∀H : SimpleGraph (Fin n), IsEFTSpanner G H W t f →
        ∀Q : SimpleGraph (Fin n), IsMinimumFTPreserver G Q W ⌊c*(f:ℝ)⌋₊ →
          extremalLightness ⌊(n:ℝ)/(c*(f:ℝ))⌋₊ (t+1)/(4*c) ≤
            competitiveLightness H Q W) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply lambda_all_orders hc hf
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

end LightEFTSpanners.CorrectedCloud
