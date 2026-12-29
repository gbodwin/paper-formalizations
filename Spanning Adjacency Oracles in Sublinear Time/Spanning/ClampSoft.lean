import Spanning.ScalePoly
import Spanning.ScreenCost

namespace Spanning.Screen
open Scales

/-- When 1/r is polylogarithmic the clamped running time of 5.3 still
has the printed soft order. Includes every fixed positive r. -/
theorem away_from_zero {f g : ℕ → ℕ} (u : Poly f) (v : Poly g) :
    Poly (fun n => f n*(1+g n)) ∧
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) (r : K),
      0 < r → 1 ≤ (1+(g n:K))*r →
      (f n:K)*(n*max 1 r) ≤ ((f n*(1+g n):ℕ):K)*(n*r) := by
  refine ⟨u.mul ((constant 1).add v),?_⟩
  intro K _ _ _ n r rp h
  have c : r ≤ (1+(g n:K))*r := by
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) rp.le)
  have a := mul_le_mul_of_nonneg_left (max_le h c) (Nat.cast_nonneg n)
  apply le_trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (f n)))
  push_cast
  exact le_of_eq (by ring)

end Spanning.Screen
