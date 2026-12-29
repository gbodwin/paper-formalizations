import VertexForce
import LightEFTSpanners.CorrectedTheorem13Runtime

namespace LightEFTSpanners.VertexLower
open SimpleGraph LightSpanners

theorem lambda_bound (n : ℕ) : extremalLightness n 5 ≤ 9+8192*Real.sqrt n := by
  have h := Raw.Binary.rational_envelope (eps:=(1/4:ℚ)) (k:=2) n (by norm_num) (by decide)
  rw [Real.sqrt_eq_rpow]
  norm_num at h
  exact h

theorem large_instance (f : ℕ) (hf : 0 < f) (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ N ≤ Fintype.card (Site m f) ∧
      C*extremalLightness (Fintype.card (Site m f)) 5 < (m:ℝ)/(1+5*(f:ℝ)^2) := by
  let A := C*(9+16384*(f:ℝ))*(1+5*(f:ℝ)^2)
  obtain ⟨s,hs⟩ := exists_nat_gt (A + N + 1)
  have ha : 0 < A := by unfold A; positivity
  have hs' : (1:ℝ) ≤ s := by linarith
  have hn : N ≤ s := by exact_mod_cast (show (N:ℝ) ≤ s by linarith)
  have hsn : 1 ≤ s := by exact_mod_cast hs'
  have hss : s ≤ s^2 := by nlinarith
  refine ⟨s^2,by omega,?_,?_⟩
  · simp only [Site,Fintype.card_prod,Fintype.card_fin]
    exact le_trans (by omega : N ≤ 2*s^2+2) (Nat.le_mul_of_pos_right _ hf)
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hroot : Real.sqrt (Fintype.card (Site (s^2) f)) ≤ 2*(f:ℝ)*s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    push_cast
    calc
      _ ≤ (4*(s:ℝ)^2)*(f:ℝ) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ (4*(s:ℝ)^2)*(f:ℝ)^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ C*((9+16384*(f:ℝ))*s) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact (lambda_bound _).trans (by linarith)
    _ < _ := by
      apply (lt_div_iff₀ (by positivity)).mpr
      push_cast
      have hlt := mul_lt_mul_of_pos_right (show A < s by linarith) (show (0:ℝ) < s by linarith)
      unfold A at hlt
      linarith

/-- The necessity assertion following Question 35. At any fixed positive f,
even an arbitrary constant multiplying λ(n,5) fails at stretch four when
q < 2f. The family has unbounded order and the denominator is attained. -/
theorem competition_obstruction (f q : ℕ) (hf : 0 < f) (hq : q < 2*f)
    (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ∃ m : ℕ, N ≤ Fintype.card (Site m f) ∧ ∃ G : SimpleGraph (Site m f),
      ∃ w : Sym2 (Site m f) → ℝ, (∀ e, 0 < w e) ∧ (∃ R, Optimal G R w q) ∧
        ∀ H, VFT G H w 4 f → ∀ R, Optimal G R w q →
          C*extremalLightness (Fintype.card (Site m f)) 5 < competitiveLightness H R w := by
  obtain ⟨m,hm,hn,hbig⟩ := large_instance f hf C hC N
  let z : Fin f := ⟨0,hf⟩
  exact ⟨m,hn,input m z,price m f,price_pos,optimum_exists _ _ _,
    fun _ h _ hr => hbig.trans_le (ratio z hm hq h hr)⟩

end LightEFTSpanners.VertexLower
