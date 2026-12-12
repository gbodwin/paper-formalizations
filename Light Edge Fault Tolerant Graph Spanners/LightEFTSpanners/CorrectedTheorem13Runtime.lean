import LightEFTSpanners.CorrectedJobStorage
import LightEFTSpanners.CorrectedIntroParameters

/-! The rational, f ≥ 2 specialization of the two polynomial-time
bounds in corrected Theorem 13. Each lightness event uses the minimum
of the extremal and explicit numerical bounds. This asks for both
bounds on the same run with the same attained comparator. -/
namespace LightEFTSpanners.Raw.Binary
open LightSpanners NativeWeighted.CorrectedIntro
open scoped NNReal

theorem rational_envelope (n : ℕ) {k : ℕ} {eps : ℚ} (he : 0 < eps) (hk : 0 < k) :
    extremalLightness n ((1+(eps:ℝ))*(2*k)) ≤
      9+2048/(eps:ℝ)*(n:ℝ)^((k:ℝ)⁻¹) := by
  have hr : 0 < (eps:ℝ) := by exact_mod_cast he
  let e : ℝ≥0 := ⟨(eps:ℝ),hr.le⟩
  have h : 0 < e := hr
  rw [← mul_assoc]
  have h' := extremal_envelope n h hk
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans h'

theorem theorem13_runtime :
    ∃ p : Polynomial ℕ, ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ) (eps : ℚ), 2 ≤ f → 0 < k → 0 < eps →
        let L := extremalLightness n ((1+(eps:ℝ))*(2*k))
        let U := 9+2048/(eps:ℝ)*(n:ℝ)^((k:ℝ)⁻¹)
        let A := algorithmTwo xs f k s eps
        (Storage xs (2*f) f k s eps 0 A ∧
          BitVerified xs (2*f) f k s eps
            (min (2+256*(f:ℝ)*L) (2+256*(f:ℝ)*U))
            (p.eval (size xs f k s eps 0)) A) ∧
        ∀ eta : ℚ, 0 < eta →
          let q := ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊
          let B := algorithmThree xs f k s eps eta
          Storage xs q f k s eps eta B ∧
          BitVerified xs q f k s eps
            (min (2+256*L/(eta:ℝ)) (2+256*U/(eta:ℝ)))
            (p.eval (size xs f k s eps eta)) B := by
  obtain ⟨p,hp⟩ := end_to_end_bits
  refine ⟨p,?_⟩
  intro n xs hv f k s eps hf hk he L U A
  have hLU : L ≤ U := rational_envelope n he hk
  obtain ⟨ha,hb⟩ := hp n xs hv f k s eps hf hk he
  refine ⟨⟨storage hv (by simp [extra]) 1,?_⟩,?_⟩
  · have h : 2+256*(f:ℝ)*L ≤ 2+256*(f:ℝ)*U :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hLU (by positivity))
    rw [min_eq_left h]
    exact ha
  · intro eta heta q B
    have hr : 0 < (eta:ℝ) := by exact_mod_cast heta
    have h : 2+256*L/(eta:ℝ) ≤ 2+256*U/(eta:ℝ) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLU (by norm_num)) hr.le)
    rw [min_eq_left h]
    refine ⟨?_,hb eta heta⟩
    change Storage xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps eta B
    rw [← budget_eq heta]
    exact storage hv rfl (extra eta f+1)

end LightEFTSpanners.Raw.Binary
