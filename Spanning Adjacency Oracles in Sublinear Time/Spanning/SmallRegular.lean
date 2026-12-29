import Spanning.RegularParameters

namespace Spanning.Regular
open Finset Color
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {G : Graph (Vertex n)} {D C r : K}

theorem small_input (p : Parameters G D C r) :
    r*(G.card:K) ≤ C^2*(n:K)*D^2 := by
  have a : 0 ≤ C := zero_le_one.trans p.cp
  have b := p.dp
  apply le_trans (mul_le_mul p.bound (sparse_input p) (Nat.cast_nonneg _) (by positivity))
  exact le_of_eq (by ring)

theorem fallback_3 (p : Parameters G D C r) (small : D^2 ≤ n) :
    Spanner G G 3 ∧ r*(G.card:K) ≤ C^2*(n:K)^2 := by
  constructor
  · apply spanner_of_edges Subset.rfl
    exact fun _ h => (Short.edge h).relax (by decide)
  · apply (small_input p).trans
    rw [pow_two (n:K),← mul_assoc (C^2)]
    exact mul_le_mul_of_nonneg_left small (by positivity)

theorem fallback_5 (p : Parameters G D C r) (small : D^3 ≤ n) :
    Spanner G G 5 ∧ D*r*(G.card:K) ≤ C^2*(n:K)^2 := by
  constructor
  · apply spanner_of_edges Subset.rfl
    exact fun _ h => (Short.edge h).relax (by decide)
  · rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (small_input p) p.dp.le).trans
    have := mul_le_mul_of_nonneg_left small (show 0 ≤ C^2*(n:K) by positivity)
    linarith

end Spanning.Regular
