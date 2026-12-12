import OnlineReachabilityPreservers.WengerPrimeScale

/-! Width selection with one extra layer reserved on each axis.
The unused vertex layer allows padding of the literal benchmark. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.WengerPrime

/-- Fit as many layers as the budget permits after reserving one,
subject to a cap b on the number of available layers. -/
theorem layers {a q b k f : ℕ} (enough : 512 ≤ k) (posF : 0 < f)
    (big : f*(k+1) ≤ q) (cap : q ≤ b)
    (small : q^3 ≤ f*a) (large : a ≤ 2*(b*q^2)) :
    ∃ w : ℕ, k ≤ w ∧ w ≤ b ∧ (w+1)*q^2 ≤ a ∧ a ≤ 2*(w*q^2) ∧
      (256*a ≤ 257*(w*q^2) ∨ w = b) := by
  have kq : k+1 ≤ q := (Nat.le_mul_of_pos_left _ posF).trans big
  let w := min b (a/q^2-1)
  have pos : 0 < q^2 := pow_pos (by omega) _
  have floorLower : k+1 ≤ a/q^2 := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    apply Nat.le_of_mul_le_mul_left _ posF
    apply le_trans _ small
    calc
      _ = (f*(k+1))*q^2 := by ring
      _ ≤ q*q^2 := Nat.mul_le_mul_right _ big
      _ = _ := by ring
  have long : k ≤ w := by dsimp only [w]; omega
  have spare : (w+1)*q^2 ≤ a :=
    (Nat.mul_le_mul_right _ (show w+1 ≤ a/q^2 by dsimp only [w]; omega)).trans
      (Nat.div_mul_le_self _ _)
  refine ⟨w, long, min_le_left _ _, spare, ?_⟩
  by_cases full : w = b
  · exact ⟨by rwa [full], Or.inr full⟩
  have next : a < (w+2)*q^2 := by
    rw [show w+2 = a/q^2+1 by dsimp only [w] at *; omega, Nat.mul_comm]
    exact Nat.lt_mul_div_succ a pos
  have fits : 256*a ≤ 257*(w*q^2) := calc
    _ ≤ 256*((w+2)*q^2) := Nat.mul_le_mul_left _ next.le
    _ = (256*(w+2))*q^2 := by ring
    _ ≤ (257*w)*q^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  exact ⟨by omega, Or.inl fits⟩

end OnlineReachabilityPreservers.WengerPrime
