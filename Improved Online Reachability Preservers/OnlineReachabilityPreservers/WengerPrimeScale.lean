import OnlineReachabilityPreservers.WengerPrimeCover

/-! Conversion of the sixth-power window to load bounds on both axes. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.WengerPrime

/-- A prime-power scale for both orders of the budgets. The two square bounds
address the saturated width and saturated degree, respectively. -/
theorem exists_scale {n p : ℕ} (large : 65536^6 ≤ n*p)
    (vertices : n ≤ 6*p) (paths : p ≤ 24*n) :
    ∃ r e : ℕ, r.Prime ∧ (e = 1 ∨ e = 2) ∧ let q := r^e
      93000 ≤ q ∧ 12*(n*p) ≤ 5*q^6 ∧ 4*q^6 ≤ 39*(n*p) ∧
      q^3 ≤ 16*n ∧ q^3 ≤ 8*p ∧ n ≤ 2*q^3 ∧ p ≤ 4*q^3 ∧
      2*n^2 ≤ 19*p*q^3 ∧ p^2 ≤ 76*n*q^3 := by
  obtain ⟨r, e, prime, degree, big, lo, hi⟩ := field_in_sixth_window large
  refine ⟨r, e, prime, degree, ?_⟩
  dsimp only
  generalize r^e = q at *
  have vn : n^2 ≤ 6*(n*p) := by
    convert Nat.mul_le_mul_left n vertices using 1 <;> ring
  have vp : p^2 ≤ 24*(n*p) := by
    convert Nat.mul_le_mul_left p paths using 1 <;> ring
  have pn : n*p ≤ 24*n^2 := by
    convert Nat.mul_le_mul_left n paths using 1
    ring
  have pp : n*p ≤ 6*p^2 := by
    convert Nat.mul_le_mul_right p vertices using 1
    ring
  have root (a b : ℕ) (h : a^2 ≤ b^2) : a ≤ b :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) h
  refine ⟨big, lo, hi, root _ _ ?_, root _ _ ?_, root _ _ ?_, root _ _ ?_,
    root _ _ ?_, root _ _ ?_⟩
  · rw [← pow_mul, mul_pow]
    norm_num
    omega
  · rw [← pow_mul, mul_pow]
    norm_num
    omega
  · rw [mul_pow, ← pow_mul]
    norm_num
    omega
  · rw [mul_pow, ← pow_mul]
    norm_num
    omega
  · apply Nat.le_of_mul_le_mul_left (c := 5) _ (by decide)
    calc
      _ = 20*(n^3*n) := by ring
      _ ≤ 20*((6*p)^3*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left vertices _))
      _ = 360*p^2*(12*(n*p)) := by ring
      _ ≤ 360*p^2*(5*q^6) := Nat.mul_le_mul_left _ lo
      _ ≤ 361*p^2*(5*q^6) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left (c := 5) _ (by decide)
    calc
      _ = 5*(p^3*p) := by ring
      _ ≤ 5*((24*n)^3*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left paths _))
      _ = 5760*n^2*(12*(n*p)) := by ring
      _ ≤ 5760*n^2*(5*q^6) := Nat.mul_le_mul_left _ lo
      _ ≤ 5776*n^2*(5*q^6) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by ring

end OnlineReachabilityPreservers.WengerPrime
