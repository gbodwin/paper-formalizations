import Better.Middle

namespace Better.Balls
open Finset

/-- The same balanced parameters used by the spanner construction, with
an admissible integer scale b, and the extra near-saturation inequalities. -/
def BalancedInput (L n E b m p : ℕ) : Prop :=
  E^3 ≤ n ∧ 8*n ≤ b^7*E^3 ∧ b^7*E^3 ≤ 1024*n ∧
  L < E ∧ L*E < b^2 ∧ L*E^13 < n^2 ∧
  p^2 ≤ m*E^3 ∧ p ≤ (b*E)^2 ∧ p*b^3 ≤ 8*m*(b*E) ∧
  (b*E)^2 ≤ 4*p ∧ b^4*E ≤ 16*m ∧ m ≤ 8*b^4*E

theorem saturated {t L : ℕ} (h : L < t) :
    BalancedInput L (t^27) (t^2) (2*t^3) (t^14) (t^10) := by
  have pos : 0 < t := by omega
  have e : L < t^2 := h.trans_le (Nat.le_self_pow (by decide) _)
  have hi : L*t^2 < (2*t^3)^2 := by
    calc
      _ < t*t^2 := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = t^3 := by ring
      _ ≤ 2*t^3 := by omega
      _ ≤ _ := Nat.le_self_pow (by decide) _
  have sep : L*(t^2)^13 < (t^27)^2 := by
    calc
      _ < t*(t^2)^13 := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = t^27 := by ring
      _ ≤ _ := Nat.le_self_pow (by decide) _
  refine ⟨?_,?_,?_,e,hi,sep,?_,?_,?_,?_,?_,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by decide)
  all_goals (ring_nf; omega)

/-- A normalized budget for a sublist of d requests on the same m vertices.
One may choose the direct m+d² allowance or the m·d^(1/3) term alone from
Theorem 10, even dropping its other positive term and all prefactors. -/
def Booked (m d c : ℕ) : Prop := m+d^2 ≤ c ∨ m^3*d ≤ c^3

theorem price_per_group {t d c : ℕ} (hd : d ≤ t^10)
    (h : Booked (t^14) d c) : t^7*d ≤ c := by
  rcases h with h|h
  · have a : t^7*d ≤ (t^7)^2 + d^2 := by nlinarith [sq_nonneg (t^7-d)]
    rw [← pow_mul] at a
    exact a.trans h
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = t^21*d^2*d := by ring
    _ ≤ t^21*(t^10)^2*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hd 2))
    _ = t^41*d := by ring
    _ ≤ t^42*d := Nat.mul_le_mul_right _ (by
      by_cases ht : 0 < t
      · exact Nat.pow_le_pow_right ht (by decide)
      simp [Nat.eq_zero_of_not_pos ht])
    _ = (t^14)^3*d := by ring
    _ ≤ _ := h

/-- Arbitrary nonuniform partitions and overlapping covers have the same
barrier if every group is charged independently on the whole cluster. -/
theorem split_barrier {t K : ℕ} (big : K < t) {ι : Type*} (I : Finset ι)
    (d c : ι → ℕ) (small : ∀ i ∈ I, d i ≤ t^10)
    (cover : t^10 ≤ ∑ i ∈ I, d i)
    (charge : ∀ i ∈ I, Booked (t^14) (d i) (c i)) :
    K*t^2*t^14 < ∑ i ∈ I, c i := by
  have pos : 0 < t := by omega
  calc
    _ < t*t^2*t^14 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right big (by positivity)) (by positivity)
    _ = t^7*t^10 := by ring
    _ ≤ t^7*(∑ i ∈ I, d i) := Nat.mul_le_mul_left _ cover
    _ = ∑ i ∈ I, t^7*d i := mul_sum _ _ _
    _ ≤ _ := sum_le_sum fun i hi => price_per_group (small i hi) (charge i hi)

end Better.Balls
