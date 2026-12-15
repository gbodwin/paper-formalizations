import OnlineReachabilityPreservers.FerryLayers

/-! Two intervals grow either end past half the mass when too few labels delay the cuts. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {M D c e : ℕ} {A L : ℕ → ℕ}

theorem block (mono : Monotone A)
    (step : ∀ r, min (A r) (M - A (r+1)) + 2*D*A r ≤ 2*D*A (r+1) + c*L r)
    (budget : 8*c*(∑ r ∈ range e, L r) < D*M)
    (a j : ℕ) (fit : a+j*D ≤ e) :
    8*j*min (A a) (M-A (a+j*D)) + 16*A a < 16*A (a+j*D) + M := by
  have le : (∑ i ∈ range (j*D), L (a+i)) ≤ ∑ i ∈ range e, L i := by
    apply le_trans _ (sum_le_sum_of_subset (range_mono fit))
    rw [sum_range_add]
    exact Nat.le_add_left ..
  have lo := Nat.mul_le_mul_left 8 (interval mono step a (j*D))
  have hi := (Nat.mul_le_mul_left (8*c) le).trans_lt budget
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  nlinarith only [lo,hi]

theorem growth (big : 0 < M) (mono : Monotone A)
    (lo : M ≤ 10*A 0) (hi : M ≤ 10*(M-A (14*D)))
    (step : ∀ r, min (A r) (M - A (r+1)) + 2*D*A r ≤ 2*D*A (r+1) + c*L r) :
    D*M ≤ 8*c*(∑ r ∈ range (16*D), L r) := by
  by_contra! budget
  have x := block mono step budget 0 3 (by omega)
  have y := block mono step budget (3*D) 4 (by omega)
  have z := block mono step budget (7*D) 4 (by omega)
  have w := block mono step budget (11*D) 3 (by omega)
  rw [zero_add] at x
  rw [show 3*D+4*D=7*D by omega] at y
  rw [show 7*D+4*D=11*D by omega] at z
  rw [show 11*D+3*D=14*D by omega] at w
  have := mono (show 3*D ≤ 7*D by omega)
  have := mono (show 7*D ≤ 11*D by omega)
  have := mono (show 11*D ≤ 14*D by omega)
  by_cases h : 2*A (7*D) ≤ M
  · clear z w;omega
  · clear x y;omega

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
