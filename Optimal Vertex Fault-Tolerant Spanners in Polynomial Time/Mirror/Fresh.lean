import Mirror.Outside
namespace PolynomialVFT.Mirror
open Generate.Field

/-- Exact coverage beyond every prescribed finite collection of fixed-base
projection tests and fixed polynomial packet thresholds. -/
theorem fresh (K N : ℕ) :
    ∃ p q r D : ℕ, ∃ _ : Fact p.Prime, ∃ _ : NeZero q,
      K < p ∧ 15 < D ∧ K < D ∧ N < q ∧ 2^71 < q ∧ D^K < q ∧
      2*q = p^(r+1)+3 ∧
      (∀ a j : ℕ, a.Prime → q ≠ a^j) ∧
      (∀ b, 2 ≤ b → b ≤ K → ¬Prior b q D) ∧
      Nat.clog q (q^D) = D ∧
      ∀ n, Nat.clog q n = D →
        ∃ d, 1 ≤ d ∧ d ≤ D ∧ ∃ T : Tensor (r+1), Meets p r q n D d T := by
  obtain ⟨p,hp,ht⟩ := Nat.exists_infinite_primes (K+17)
  have : Fact p.Prime := ⟨ht⟩
  let D := scale p K+K+16
  have hd : scale p K < D := by unfold D; omega
  have hd' : 15 < D ∧ K < D := by unfold D;omega
  obtain ⟨i,hi,hq,hprior⟩ := outside ht (by omega) (by omega : K < p) hd (N+2^71+D^K)
  let q := candidate p i
  let r := 2*i-1
  have hr : r+1 = 2*i := by unfold r;omega
  obtain ⟨he,m,hm⟩ := form ht (by omega) i
  have hq' : N+2^71+D^K < q := hq
  have he' : 2*q = p^(r+1)+3 := by rw [hr];exact he
  have : NeZero q := ⟨by omega⟩
  refine ⟨p,q,r,D,inferInstance,inferInstance,by omega,hd'.1,hd'.2,by omega,by omega,by omega,
    he',?_,hprior,Nat.clog_pow _ _ (by omega),?_⟩
  · intro a j ha h
    change q = 4*m+2 at hm
    have hj : 2 ∣ a^j := by rw [← h];omega
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).mp (Nat.prime_two.dvd_of_dvd_pow hj)
    subst a
    have hj2 : 2 ≤ j := by
      by_contra! hc
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 1 by omega)
      omega
    have : 4 ∣ q := by rw [h];exact Nat.pow_dvd_pow 2 hj2
    omega
  · intro n hn
    apply range_exact (by omega) (Or.inr (by omega)) (by omega) hn.symm (by omega)
    right
    rw [show 2*q-p^(r+1) = 3 by omega]
    exact log_room (by omega)

end PolynomialVFT.Mirror
