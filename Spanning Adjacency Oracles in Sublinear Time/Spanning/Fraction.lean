import Spanning.Padding

namespace Spanning.Random
open Finset
variable {A : Type} [Fintype A] [Nonempty A]

theorem fraction (p : A → Prop) [DecidablePred p] (f : A → ℚ)
    (m : ℕ) (bound : average f * (m:ℚ) ≤ 1)
    (h : ∀ a, (if p a then (1:ℚ) else 0) ≤ f a) :
    (univ.filter p).card * m ≤ Fintype.card A := by
  have pos : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have small : ((univ.filter p).card : ℚ) ≤ ∑ a, f a := by
    simpa only [← sum_filter,sum_const, nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) fun a _ => h a)
  rw [average,div_mul_eq_mul_div,div_le_iff₀ pos,one_mul] at bound
  exact_mod_cast (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg m)).trans bound

end Spanning.Random
