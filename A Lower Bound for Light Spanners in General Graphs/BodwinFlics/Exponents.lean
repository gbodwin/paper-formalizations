import BodwinFlics.Statements

/-! The passage from the main stretch to exact odd stretch, pp. 2 and 10–11.
No implicit constants depend on the order of the graph. -/
namespace BodwinFlics
open SimpleGraph LightSpanners

theorem lower_power {k : ℕ} (hk : 2 ≤ k) {A B ε L x : ℝ}
    (hB : 0 < B) (hL : 0 ≤ L) (hx : 0 ≤ x)
    (hscale : ε^(2*k-1)*x ≤ A) (hlower : x ≤ B*ε*L^k) :
    x^2 ≤ max 1 (B^(2*k-1)*A) * L^(2*k-1) := by
  let p := 2*k-1
  have hp : p+1 = 2*k := by dsimp [p]; omega
  let C := max 1 (B^p*A)
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  change x^2 ≤ C * L^p
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) (by positivity)
  calc
    (x^2)^k = x^p*x := by rw [← pow_mul, ← hp, pow_succ]
    _ ≤ (B*ε*L^k)^p*x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hlower p) hx
    _ = B^p * (ε^p*x) * (L^p)^k := by
      rw [mul_pow, mul_pow, ← pow_mul L, Nat.mul_comm k p, pow_mul]
      ring
    _ ≤ B^p * A * (L^p)^k := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale (by positivity)) (by positivity)
    _ ≤ C^k * (L^p)^k := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ hC (by omega))) (by positivity)
    _ = _ := (mul_pow C (L^p) k).symm

theorem corollary5_of_lower {k : ℕ} (hk : 2 ≤ k) (h : LowerFamily k) : FixedStretch k := by
  obtain ⟨A,B,_,hB,n₀,h⟩ := h
  refine ⟨max 1 (B^(2*k-1)*A), lt_of_lt_of_le zero_lt_one (le_max_left _ _), n₀, ?_⟩
  intro n hn
  obtain ⟨ε,X,hε,hX⟩ := h n hn
  refine ⟨X,fun H hs => ?_⟩
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : 2*(k:ℝ)-1 ≤ stretch k ε := by
    unfold stretch
    nlinarith [hε.1]
  exact lower_power hk hB (X.ratio_nonneg H) (Nat.cast_nonneg n)
    hε.2.2.2 (hX H (spanner_mono X.nonneg hs ht))

/-- Theorem 4 at k=2 makes the three-spanner case unconditional,
because the required girth parameter is one. -/
theorem three_spanners_of_reduction (h : GC 1 → GirthFamily 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ X : Input n, ∀ H, IsSpanner X.G H X.w 3 →
        (n:ℝ)^2 ≤ C * X.ratio H ^ 3 := by
  have hf := corollary5_of_lower (k := 2) le_rfl (lower_of_girth (h gc_one))
  unfold FixedStretch at hf
  norm_num at hf
  exact hf

end BodwinFlics
