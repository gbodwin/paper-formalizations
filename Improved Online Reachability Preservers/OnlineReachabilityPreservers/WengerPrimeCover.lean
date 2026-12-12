import OnlineReachabilityPreservers.WengerPrimeInterval
import Mathlib.Tactic.NormNum.Prime

/-! A kernel-checked finite cover by prime squares below the threshold
of the prime interval estimate. Adjacent windows overlap. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.WengerPrime

private def rest : List ℕ :=
  [337, 373, 419, 467, 523, 587, 659, 739, 829, 929, 1039, 1163, 1307, 1459, 1637,
   1831, 2053, 2297, 2579, 2897, 3253, 3643, 4093, 4597, 5153, 5791, 6491, 7283,
   8179, 9187, 10321, 11597, 13033, 14639, 16451, 18481, 20771, 23339, 26227, 29473,
   33119, 37217, 41813, 46993, 52813, 59357, 66701, 74959, 84247, 94651, 106373,
   119551, 134363, 151009, 169709, 190717, 214309, 240859, 270701]

set_option maxRecDepth 4096 in
private theorem primes : ∀ r ∈ (307 :: rest), Nat.Prime r ∧ 307 ≤ r := by
  unfold rest
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

private theorem overlap : (307 :: rest).IsChain (fun r s => 48*s^12 ≤ 195*r^12) := by
  decide +kernel

private theorem cover {P a : ℕ} {l : List ℕ}
    (valid : ∀ r ∈ a::l, Nat.Prime r ∧ 307 ≤ r)
    (links : (a::l).IsChain (fun r s => 48*s^12 ≤ 195*r^12))
    (first : 4*a^12 ≤ 39*P) (last : 12*P ≤ 5*((a::l).getLast (by simp))^12) :
    ∃ r : ℕ, Nat.Prime r ∧ 307 ≤ r ∧ 12*P ≤ 5*r^12 ∧ 4*r^12 ≤ 39*P := by
  induction l generalizing a with
  | nil =>
    obtain ⟨prime, big⟩ := valid a (by simp)
    exact ⟨a, prime, big, last, first⟩
  | cons b l ih =>
    by_cases fits : 12*P ≤ 5*a^12
    · obtain ⟨prime, big⟩ := valid a (by simp)
      exact ⟨a, prime, big, fits, first⟩
    · obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp links
      exact ih (a := b) (fun r hr => valid r (List.mem_cons_of_mem _ hr)) tail (by omega) last

/-- Every product from 65536^6 on admits either a prime or the square
of a prime in the required window. -/
theorem field_in_sixth_window {P : ℕ} (large : 65536^6 ≤ P) :
    ∃ r e : ℕ, r.Prime ∧ (e = 1 ∨ e = 2) ∧ 93000 ≤ r^e ∧
      12*P ≤ 5*(r^e)^6 ∧ 4*(r^e)^6 ≤ 39*P := by
  by_cases huge : 60000000000^6 ≤ P
  · obtain ⟨q, prime, big, lo, hi⟩ := prime_in_sixth_window huge
    refine ⟨q, 1, prime, Or.inl rfl, ?_⟩
    rw [pow_one]
    exact ⟨by omega, lo, hi⟩
  · have lower : 4*307^12 ≤ 39*P :=
      (show 4*307^12 ≤ 39*65536^6 by decide).trans (Nat.mul_le_mul_left _ large)
    have upper : 12*P ≤ 5*((307::rest).getLast (by simp))^12 :=
      (Nat.mul_le_mul_left 12 (le_of_not_ge huge)).trans (by decide +kernel)
    obtain ⟨r, prime, big, lo, hi⟩ := cover primes overlap lower upper
    refine ⟨r, 2, prime, Or.inr rfl, (show 93000 ≤ 307^2 by decide).trans
      (Nat.pow_le_pow_left big _), ?_⟩
    rw [← pow_mul]
    exact ⟨lo, hi⟩

/-- The same prime table has a suffix covering both the ninth-power
quadratic windows and the fifteenth-power Hermitian windows. -/
theorem overlapping_prime_squares :
    ∃ l : List ℕ, (∀ r ∈ 739 :: l, Nat.Prime r ∧ 739 ≤ r) ∧
      (739 :: l).getLast (by simp) = 270701 ∧
      (739 :: l).IsChain (fun a b => 8*b^18 ≤ 78*a^18) ∧
      (739 :: l).IsChain (fun a b => 8*b^30 ≤ 273*a^30) := by
  refine ⟨rest.drop 8, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have large : ∀ r ∈ 739 :: rest.drop 8, 739 ≤ r := by decide +kernel
  intro r hr
  change r ∈ (307 :: rest).drop 8 at hr
  exact ⟨(primes r (List.mem_of_mem_drop hr)).1, large r hr⟩

end OnlineReachabilityPreservers.WengerPrime
