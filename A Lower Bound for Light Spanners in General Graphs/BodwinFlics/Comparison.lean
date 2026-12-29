import BodwinFlics.FiniteOrders

/-! §3. Pointwise comparisons and the induction in Theorem 9.
No claim about the domain of the external upper estimates is imported.
The obstruction below records why their unbounded uniform reading
cannot be an input to the verification. -/
namespace BodwinFlics
open SimpleGraph LightSpanners

/-- At fixed nontrivial order the product ε times lightness is unbounded.
This also applies when the proposed constant absorbs any function of n,k. -/
theorem unbounded_epsilon (n k : ℕ) (hn : 2 ≤ n) :
    ∃ X : Input n, ∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ H, IsSpanner X.G H X.w (stretch k ε) → C < ε * X.ratio H := by
  obtain ⟨X,_,_,hX,hr⟩ := unit_tree n (by omega)
  refine ⟨X,fun C => ⟨max 0 C + 1,by linarith [le_max_left (0:ℝ) C],fun H hs => ?_⟩⟩
  rw [hr _ H hs,hX hn,mul_one]
  linarith [le_max_right (0:ℝ) C]

variable {k n : ℕ} {A B ε L : ℝ}

/-- Cancellation for the second proposed improvement. The upper estimate
is a pointwise numerical hypothesis about the same instance and spanner. -/
theorem comparison_inverse (hA : 0 ≤ A) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hlo : (n:ℝ) ≤ A * (ε*L)^k)
    (hhi : (n:ℝ)*(ε*L) ≤ B * gamma n k) :
    (n:ℝ)^(k+1) ≤ A * B^k * gamma n k ^ k := by
  calc
    _ = (n:ℝ)^k * n := pow_succ _ _
    _ ≤ (n:ℝ)^k * (A * (ε*L)^k) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = A * ((n:ℝ)*(ε*L))^k := by rw [mul_pow]; ring
    _ ≤ A * (B*gamma n k)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi _) hA
    _ = _ := by rw [mul_pow]; ring

/-- Fix a constant positive ε for the first proposed improvement.
The new constant can depend on that choice and on k. -/
theorem comparison_constant (hA : 0 ≤ A) (hε : 0 < ε) (hL : 0 ≤ L)
    (hlo : (n:ℝ) ≤ A*ε*L^k)
    (hhi : (n:ℝ)*(ε*L) ≤ B * gamma n k) :
    (n:ℝ)^(k+1) ≤ (A*ε/ε^k) * B^k * gamma n k ^ k := by
  apply comparison_inverse (by positivity) hε.le hL _ hhi
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero k hε.ne')]
  exact hlo

/-- The induction from the cited k=2 base, with every step explicit. -/
theorem girth_induction (base : GC 2)
    (step : ∀ k : ℕ, 3 ≤ k → GC (k-1) → GC k) :
    ∀ k : ℕ, 1 ≤ k → GC k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _|(_|k)
    · exact gc_one
    · exact base
    · exact step _ (by omega) (ih (by omega))

end BodwinFlics
