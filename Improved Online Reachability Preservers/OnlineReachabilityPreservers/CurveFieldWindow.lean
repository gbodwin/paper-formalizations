import OnlineReachabilityPreservers.WengerPrimeCover

/-! Field windows for the quadratic and Hermitian constructions. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.Curve

private theorem cover {P a c e : ℕ} {l : List ℕ}
    (valid : ∀ r ∈ a::l, Nat.Prime r ∧ 739 ≤ r)
    (links : (a::l).IsChain (fun r s => 8*s^(2*e) ≤ (39*c)*r^(2*e)))
    (first : 4*a^(2*e) ≤ 39*P)
    (last : 2*P ≤ c*((a::l).getLast (by simp))^(2*e)) :
    ∃ r : ℕ, Nat.Prime r ∧ 739 ≤ r ∧ 2*P ≤ c*r^(2*e) ∧ 4*r^(2*e) ≤ 39*P := by
  induction l generalizing a with
  | nil =>
    obtain ⟨prime, big⟩ := valid a (by simp)
    exact ⟨a, prime, big, last, first⟩
  | cons b l ih =>
    by_cases fits : 2*P ≤ c*a^(2*e)
    · obtain ⟨prime, big⟩ := valid a (by simp)
      exact ⟨a, prime, big, fits, first⟩
    · obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp links
      rw [Nat.mul_assoc] at edge
      exact ih (a := b) (fun r hr => valid r (List.mem_cons_of_mem _ hr)) tail (by omega) last

private theorem high {P c e : ℕ} (ce : 0 < c) (ee : 0 < e)
    (huge : c*60000000000^e ≤ 2*P)
    (slack : 8*1261^e ≤ 39*c*1000^e) :
    ∃ q : ℕ, q.Prime ∧ 500000 ≤ q ∧ 2*P ≤ c*q^e ∧ 4*q^e ≤ 39*P := by
  have existsScale : ∃ m : ℕ, 2*P ≤ c*(1500*m)^e := by
    refine ⟨P, ?_⟩
    exact (show 2*P ≤ 1500*P by omega).trans
      ((Nat.le_self_pow ee.ne' (1500*P)).trans (Nat.le_mul_of_pos_left _ ce))
  let t := Nat.find existsScale
  have lo : 2*P ≤ c*(1500*t)^e := Nat.find_spec existsScale
  have big : 40000000 ≤ t := by
    by_contra! lt
    have pow := Nat.pow_lt_pow_left (show 1500*t < 60000000000 by omega) ee.ne'
    exact (not_lt_of_ge (huge.trans lo)) (Nat.mul_lt_mul_of_pos_left pow ce)
  have prev : c*(1500*(t-1))^e < 2*P :=
    lt_of_not_ge (Nat.find_min existsScale (m := t-1) (show t-1 < t by omega))
  obtain ⟨q,prime,lower,upper⟩ := WengerPrime.prime_in_interval big
  have cmp : 1000*q ≤ 1261*(1500*(t-1)) := by omega
  refine ⟨q,prime,by omega,lo.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower.le _)),?_⟩
  apply Nat.le_of_mul_le_mul_left (c := c*1000^e) _ (by positivity)
  calc
    _ = 4*c*(1000*q)^e := by ring
    _ ≤ 4*c*(1261*(1500*(t-1)))^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp _)
    _ = (4*1261^e)*(c*(1500*(t-1))^e) := by rw [mul_pow]; ring
    _ ≤ (4*1261^e)*(2*P) := Nat.mul_le_mul_left _ prev.le
    _ = (8*1261^e)*P := by ring
    _ ≤ (39*c*1000^e)*P := Nat.mul_le_mul_right _ slack
    _ = _ := by ring

/-- For either construction there is a field order q ≥ 500000 with
2P/c ≤ q^e ≤ 39P/4, for every P in the indicated range. -/
theorem field {P c e : ℕ} (shape : (e = 9 ∧ c = 2) ∨ (e = 15 ∧ c = 7))
    (large : 500000^e ≤ P) :
    ∃ r t : ℕ, r.Prime ∧ (t = 1 ∨ t = 2) ∧ 500000 ≤ r^t ∧
      2*P ≤ c*(r^t)^e ∧ 4*(r^t)^e ≤ 39*P := by
  by_cases huge : c*60000000000^e ≤ 2*P
  · have slack : 8*1261^e ≤ 39*c*1000^e := by
      rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    obtain ⟨q, prime, big, lo, hi⟩ := high (by omega) (by omega) huge slack
    refine ⟨q, 1, prime, Or.inl rfl, ?_⟩
    rw [pow_one]
    exact ⟨big, lo, hi⟩
  · obtain ⟨l, good, last, quad, herm⟩ := WengerPrime.overlapping_prime_squares
    have links : (739::l).IsChain (fun r s => 8*s^(2*e) ≤ (39*c)*r^(2*e)) := by
      rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact quad
      · exact herm
    have lower : 4*739^(2*e) ≤ 39*P := by
      apply le_trans _ (Nat.mul_le_mul_left _ large)
      rcases shape with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    have upper : 2*P ≤ c*((739::l).getLast (by simp))^(2*e) := by
      rw [last, pow_mul]
      exact (le_of_not_ge huge).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    obtain ⟨r, prime, big, lo, hi⟩ := cover good links lower upper
    refine ⟨r, 2, prime, Or.inr rfl, (show 500000 ≤ 739^2 by decide).trans
      (Nat.pow_le_pow_left big _), ?_⟩
    rw [← pow_mul]
    exact ⟨lo, hi⟩

end OnlineReachabilityPreservers.Curve
