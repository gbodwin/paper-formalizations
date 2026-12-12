import LightEFTSpanners.CorrectedPolynomialSeed
import LightEFTSpanners.CorrectedSeedExecutionBounds

/-! The two corrected randomized algorithms as binary jobs on the
original rational records. Randomness is supplied by uniform binary
words. Rejection exhaustion is included in the joint failure event. -/
namespace LightEFTSpanners.Raw.Binary
open LightSpanners

def producers (n : ℕ) := assemble (SeedMatrix.Meter.machine n)

def algorithmTwo {n : ℕ} (xs : List (Row n)) (f k s : ℕ) (eps : ℚ) :=
  two (producers n) xs f k s eps

def algorithmThree {n : ℕ} (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) :=
  three (producers n) xs f k s eps eta

theorem end_to_end :
    ∃ p : Polynomial ℕ, ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ) (eps : ℚ), 2 ≤ f → 0 < k → 0 < eps →
        Verified xs (2*f) f k s eps
          (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
          (p.eval (size xs f k s eps 0)) (algorithmTwo xs f k s eps) ∧
        ∀ eta : ℚ, 0 < eta →
          Verified xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
            (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
            (p.eval (size xs f k s eps eta)) (algorithmThree xs f k s eps eta) :=
  polynomial_of_seed SeedMatrix.Meter.machine SeedMatrix.Meter.polynomial_seed

end LightEFTSpanners.Raw.Binary
