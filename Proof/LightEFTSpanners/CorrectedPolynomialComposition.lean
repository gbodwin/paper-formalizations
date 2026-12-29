import LightEFTSpanners.CorrectedPolynomialCost

/-! One uniform polynomial, conditional on the supplied producer family.
The premise about the quoted cost has to be discharged by implementing
and pricing the seed and packing machines. A correctness proof alone
does not justify any choice of prices. -/
namespace LightEFTSpanners.Raw.Binary
open LightSpanners Polynomial

def size {n : ℕ} (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) :=
  n+xs.length+inputBits xs f k eps eta+s+1

def PolynomialFront (P : ∀ n, Front n) : Prop :=
  ∃ (cost : ∀ n, List (Row n) → ℕ → ℕ) (p : Polynomial ℕ),
    (∀ n, (P n).Contract (cost n)) ∧
    ∀ n (xs : List (Row n)) (q f k s : ℕ) (eps eta : ℚ), Valid xs →
      cost n xs q ≤ p.eval (size xs f k s eps eta)

theorem Verified.widen {n q f k s : ℕ} {xs : List (Row n)} {eps : ℚ} {L : ℝ}
    {A : Job n} {c d : ℕ} (h : Verified xs q f k s eps L c A) (hc : c ≤ d) :
    Verified xs q f k s eps L d A :=
  ⟨h.1,h.2.1,fun x => (h.2.2.1 x).trans hc,h.2.2.2⟩

theorem conditional_polynomial (P : ∀ n, Front n) (hP : PolynomialFront P) :
    ∃ p : Polynomial ℕ, ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ) (eps : ℚ), 2 ≤ f → 0 < k → 0 < eps →
        Verified xs (2*f) f k s eps
          (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
          (p.eval (size xs f k s eps 0)) (two (P n) xs f k s eps) ∧
        ∀ eta : ℚ, 0 < eta →
          Verified xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
            (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
            (p.eval (size xs f k s eps eta)) (three (P n) xs f k s eps eta) := by
  obtain ⟨cost,p,hcorrect,hcost⟩ := hP
  obtain ⟨r,hr⟩ := uniform_overhead
  refine ⟨p+r,?_⟩
  intro n xs hv f k s eps hf hk he
  constructor
  · apply (two_verified (hcorrect n) xs hv f k s eps hf hk he).widen
    rw [eval_add]
    exact Nat.add_le_add (hcost n xs _ f k s eps 0 hv) (hr n xs f k s eps 0)
  · intro eta heta
    apply (three_verified (hcorrect n) xs hv f k s eps eta hf hk he heta).widen
    rw [eval_add]
    exact Nat.add_le_add (hcost n xs _ f k s eps eta hv) (hr n xs f k s eps eta)

end LightEFTSpanners.Raw.Binary
