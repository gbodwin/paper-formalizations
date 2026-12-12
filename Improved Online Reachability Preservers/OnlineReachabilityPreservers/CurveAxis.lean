import OnlineReachabilityPreservers.CurveFieldWindow

/-! Convert a budget comparison into a layer count and a cubic bound.
The same calculation handles either axis in either construction. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.Curve

/-- Write s = i+j. The two field capacities are q^(s+i) and q^(s+j).
A one-sided comparison of the corresponding budget powers bounds
both the excess over capacity and the loss if that axis saturates. -/
theorem axis {n p q c i j s : ℕ} (h : s = i+j) (pos : 0 < s) (hn : 0 < n)
    (ratio : n^(s+j) ≤ 512*p^(s+i)) (scale : 2*(n*p) ≤ c*q^(3*s))
    (upper : 512*c^(s+i) ≤ 2^(s+i)*3^(3*s)) (tight : 512*c^i ≤ 2^i*8^s) :
    n ≤ 3*(q^i*q^s) ∧ n^2 ≤ 8*p*(q^i)^3 := by
  have total : n^(3*s) ≤ 512*(n*p)^(s+i) := calc
    _ = n^(s+i)*n^(s+j) := by rw [← pow_add, show s+i+(s+j) = 3*s by omega]
    _ ≤ n^(s+i)*(512*p^(s+i)) := Nat.mul_le_mul_left _ ratio
    _ = _ := by rw [mul_pow]; ring
  constructor
  · apply le_of_pow_le_pow_left₀ (by omega : 3*s ≠ 0) (Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_left (c := 2^(s+i)) _ (by positivity)
    calc
      _ ≤ 2^(s+i)*(512*(n*p)^(s+i)) := Nat.mul_le_mul_left _ total
      _ = 512*(2*(n*p))^(s+i) := by rw [mul_pow 2]; ring
      _ ≤ 512*(c*q^(3*s))^(s+i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
      _ = (512*c^(s+i))*(q^(3*s))^(s+i) := by rw [mul_pow]; ring
      _ ≤ (2^(s+i)*3^(3*s))*(q^(3*s))^(s+i) := Nat.mul_le_mul_right _ upper
      _ = _ := by
        rw [← pow_mul, Nat.mul_comm (3*s), pow_mul q (s+i), pow_add q s i, Nat.mul_comm (q^s) (q^i)]
        rw [mul_pow 3]
        ring
  · apply le_of_pow_le_pow_left₀ pos.ne' (Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_left (c := 2^i*n^s) _ (by positivity)
    calc
      _ = 2^i*n^(3*s) := by
        rw [show 3*s = s+2*s by omega, pow_add, pow_mul]
        ring
      _ ≤ 2^i*(512*(n*p)^(s+i)) := Nat.mul_le_mul_left _ total
      _ = (512*(n*p)^s)*(2*(n*p))^i := by rw [pow_add, mul_pow 2]; ring
      _ ≤ (512*(n*p)^s)*(c*q^(3*s))^i :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
      _ = (512*c^i)*((n*p)^s*(q^(3*s))^i) := by rw [mul_pow c]; ring
      _ ≤ (2^i*8^s)*((n*p)^s*(q^(3*s))^i) := Nat.mul_le_mul_right _ tight
      _ = _ := by
        rw [← pow_mul, Nat.mul_comm (3*s), pow_mul, pow_mul (q^i)]
        simp only [mul_pow]
        ring

/-- Use one layer for padding. The product bound and the opposite-axis
cap provide enough layers on this side for the rounding estimate. -/
theorem layers {n p A B S C : ℕ} (product : A*B = S)
    (large : 500000 ≤ A) (opposite : 0 < B) (cap : A ≤ C)
    (high : 4*S^3 ≤ 39*(n*p)) (vertex : n ≤ 3*(A*S)) (path : p ≤ 3*(B*S)) :
    ∃ w : ℕ, 16384 ≤ w ∧ w ≤ C ∧ (w+1)*S ≤ n ∧ n ≤ 3*(w*S) ∧
      (256*n ≤ 257*(w*S) ∨ w = C) := by
  have pos : 0 < S := product ▸ Nat.mul_pos (by omega) opposite
  have bound : 4*(A*S) ≤ 117*n := by
    apply Nat.le_of_mul_le_mul_right (c := B*S) _ (Nat.mul_pos opposite pos)
    calc
      _ = 4*S^3 := by rw [← product]; ring
      _ ≤ 39*(n*p) := high
      _ ≤ 39*(n*(3*(B*S))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ path)
      _ = _ := by ring
  let w := min C (n/S-1)
  have floorLower : 16385 ≤ n/S := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have h := Nat.mul_le_mul_right S large
    omega
  have long : 16384 ≤ w := by dsimp only [w]; omega
  have spare : (w+1)*S ≤ n :=
    (Nat.mul_le_mul_right _ (show w+1 ≤ n/S by dsimp only [w]; omega)).trans
      (Nat.div_mul_le_self _ _)
  refine ⟨w, long, min_le_left _ _, spare, ?_⟩
  by_cases full : w = C
  · rw [full]
    exact ⟨vertex.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cap)), Or.inr rfl⟩
  have next : n < (w+2)*S := by
    rw [show w+2 = n/S+1 by dsimp only [w] at *; omega, Nat.mul_comm]
    exact Nat.lt_mul_div_succ n pos
  have fits : 256*n ≤ 257*(w*S) := calc
    _ ≤ 256*((w+2)*S) := Nat.mul_le_mul_left _ next.le
    _ = (256*(w+2))*S := by ring
    _ ≤ (257*w)*S := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  exact ⟨by omega, Or.inl fits⟩

end OnlineReachabilityPreservers.Curve
