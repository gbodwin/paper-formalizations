import Intervals.Family

namespace PolynomialVFT.Interval

/-- A prime satisfying the interval certificate need not satisfy the degree
test at eight chunks. It is not claimed to be the largest prime. -/
theorem obstruction (N : ℕ) :
    ∃ q p : ℕ, N ≤ q ∧ 2^71 < q ∧ ¬IsPrimePow q ∧
      Nat.clog q (q^8) = 8 ∧ p.Prime ∧ 12*q < 7*p ∧ p < 2*q ∧
      ∀ d : ℕ, q^8 ≤ p^d*(p/2) → 8*p < q*(2*d) := by
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (2*N+2^74)
  let q := 6*(2*p/21+1)
  have hq : 2^71 < q := by unfold q; omega
  have hl : 12*q < 7*p := by unfold q; omega
  have hu : 4*p < 7*q := by unfold q; omega
  refine ⟨q,p,by unfold q; omega,hq,?_,Nat.clog_pow _ _ (by omega),hp,hl,by omega,?_⟩
  · intro he
    obtain ⟨r,k,hr,_,hk⟩ := (isPrimePow_nat_iff q).mp he
    have h2 : 2 ∣ r^k := by rw [hk]; unfold q; omega
    have h3 : 3 ∣ r^k := by rw [hk]; unfold q; omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp
      (Nat.prime_two.dvd_of_dvd_pow h2)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  · intro d hd
    by_cases h : 7 ≤ d
    · exact lt_of_lt_of_le (by omega : 8*p < q*(2*7))
        (Nat.mul_le_mul_left q (by omega))
    have ha : q^8 ≤ (2*q)^6*q := hd.trans (Nat.mul_le_mul
      ((Nat.pow_le_pow_right hp.pos (by omega : d ≤ 6)).trans
        (Nat.pow_le_pow_left (by omega : p ≤ 2*q) 6)) (by omega))
    have hv := Nat.mul_lt_mul_of_pos_left (by omega : 64 < q) (by positivity : 0 < q^7)
    nlinarith only [hv,ha]

/-- From fifteen chunks onward the conservative budget alone never suffices. -/
theorem cutoff {q n D p d : ℕ} (hq : 2^71 ≤ q) (hD : D = Nat.clog q n)
    (hd : 15 ≤ D) (hp : p < 2*q) (he : 7*d ≤ 6*D) : p^d*(p/2) < n := by
  have h1 : 2^d ≤ q^(D-d-2) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hq _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : q^(D-1) < n := (Nat.lt_clog_iff_pow_lt (by omega : 1 < q)).mp (by omega)
  refine lt_of_le_of_lt ?_ h2
  calc
    _ ≤ (2*q)^d*q := Nat.mul_le_mul (Nat.pow_le_pow_left hp.le _) (by omega)
    _ = 2^d*q^(d+1) := by rw [mul_pow,pow_succ,mul_assoc]
    _ ≤ q^(D-d-2)*q^(d+1) := Nat.mul_le_mul_right _ h1
    _ = _ := by rw [← pow_add,show D-d-2+(d+1)=D-1 by omega]

open Real in
theorem ceiling_gap :
    log 1000 / log 100 = 3/2 ∧ 4*(log 1000 / log 100)*100 = 600 ∧
    log 1000 / log 100 < (Nat.clog 600 1000 : ℝ) := by
  have hl : log 1000 / log 100 = 3/2 := by
    apply (div_eq_iff (log_pos (by norm_num : (1:ℝ) < 100)).ne').mpr
    have ht := congrArg log (show (1000:ℝ)^2 = 100^3 by norm_num)
    rw [log_pow,log_pow] at ht
    push_cast at ht
    linarith only [ht]
  rw [hl,show Nat.clog 600 1000 = 2 by decide]
  norm_num

end PolynomialVFT.Interval
