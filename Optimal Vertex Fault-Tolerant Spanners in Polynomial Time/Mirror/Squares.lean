import Mirror.Range
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Pow

namespace PolynomialVFT.Mirror
open Generate.Field
variable {p P D q k n : ℕ}

theorem log_room (hp : 128 ≤ P) : 3*(2*Nat.clog 2 P+2) ≤ P := by
  let L := Nat.clog 2 P
  have h : 6 < L := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have ht (j : ℕ) (hj : 7 ≤ j) : 3*(2*j+2) ≤ 2^(j-1) := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j.succ-1=j-1+1 by omega,pow_succ]
      omega
  exact (ht L h).trans ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by
    change L-1 < L
    omega)).le

theorem residue (hp : p.Prime) (hl : 3 ≤ p) : ∃ j : ℕ, p^2 = 8*j+1 := by
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd a with ⟨t,ht⟩|⟨t,ht⟩
  · refine ⟨t*(2*t+1),?_⟩
    rw [ha,ht];ring
  · refine ⟨(2*t+1)*(t+1),?_⟩
    rw [ha,ht];ring

theorem square_band [Fact p.Prime] [NeZero q] (hp : 17 ≤ p)
    (he : 2*q = p^2 + (8*k+3)) (hw : (8*k+3)*(2*Nat.clog 2 (p^2)+2) ≤ p^2)
    (hD : D = Nat.clog q n) (hd : 4 ≤ D) :
    (∀ s t : ℕ, s.Prime → q ≠ s^t) ∧
    ∃ d, 1 ≤ d ∧ d ≤ D ∧ ∃ T : Tensor 2, Meets p 1 q n D d T := by
  constructor
  · obtain ⟨j,hj⟩ := residue (Fact.out : p.Prime) (by omega)
    have hv := Nat.pow_le_pow_left hp 2
    intro s t hs e
    have ht : 2 ∣ s^t := by rw [← e]; omega
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp
      (Nat.prime_two.dvd_of_dvd_pow ht)
    subst s
    have hh : 2 ≤ t := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 1 by omega)
      omega
    have h4 : 4 ∣ q := by rw [e]; exact Nat.pow_dvd_pow 2 hh
    omega
  · apply range_exact (by omega) (Or.inl le_rfl) (show p^2 < 2*q by omega) hD hd
    right
    rw [show 2*q-p^2 = 8*k+3 by omega]
    exact hw

/-- The characteristic and the ceiling may both grow. The number of
maps remains below twice the size of the prescribed alphabet. -/
theorem unbounded (C N D : ℕ) (hd : 4 ≤ D) :
    ∃ p q : ℕ, ∃ _ : Fact p.Prime, ∃ _ : NeZero q,
      C < p ∧ N < q ∧ 2*q = p^2 + 3 ∧
      (∀ s t : ℕ, s.Prime → q ≠ s^t) ∧ Nat.clog q (q^D) = D ∧
      ∃ d, 1 ≤ d ∧ d ≤ D ∧ ∃ T : Tensor 2, Meets p 1 q (q^D) D d T := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (2*N+C+17)
  have : Fact p.Prime := ⟨h⟩
  obtain ⟨j,hj⟩ := residue h (by omega)
  let q := 4*j+2
  have he : 2*q = p^2 + 3 := by unfold q;omega
  have hv := Nat.pow_le_pow_left (show 17 ≤ p by omega) 2
  have hh := Nat.le_self_pow (by decide : 2 ≠ 0) p
  have : NeZero q := ⟨by omega⟩
  have ht := Nat.clog_pow q D (by omega)
  obtain ⟨h1,h2⟩ := square_band (p:=p) (k:=0) (by omega) he
    (log_room (by omega)) ht.symm hd
  exact ⟨p,q,inferInstance,inferInstance,by omega,by omega,he,h1,ht,h2⟩

end PolynomialVFT.Mirror
