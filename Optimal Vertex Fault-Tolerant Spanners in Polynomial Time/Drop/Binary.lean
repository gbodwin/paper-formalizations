import Drop.Range
import Mathlib.Data.Nat.Prime.Pow
namespace PolynomialVFT.Drop
open Generate.Field
variable {r q k n D : ℕ}

theorem width (hr : 5 ≤ r) : 4*(r+1) ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ]; omega

theorem binary_band (hr : 5 ≤ r) (hk : 1 ≤ k) (hw : 4*(r+1)*k ≤ 2^r)
    (hq : q = 2^r + 2*k) (hD : D = Nat.clog q n) (hd : 4 ≤ D) :
    (∀ s t : ℕ, s.Prime → q ≠ s^t) ∧
    ∃ d, 1 ≤ d ∧ d ≤ D ∧ ∃ T : Tensor (r+1), Meets 2 r q n D d T := by
  constructor
  · intro s t hs he
    have h1 : 2 ∣ 2^r := dvd_pow_self _ (by omega)
    have ht : 2 ∣ s^t := by rw [← he]; omega
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp
      (Nat.prime_two.dvd_of_dvd_pow ht)
    subst s
    have hl : r < t := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ t by omega)
    rw [pow_succ] at hh
    have := (Nat.mul_le_mul_right k (show 4 ≤ 4*(r+1) by omega)).trans hw
    omega
  · apply range_exact (by omega) hD hd (by omega)
    right
    rw [hq,Nat.add_sub_cancel_left]
    nlinarith only [hw]

theorem infinite_slice (hr : 5 ≤ r) (hd : 4 ≤ D) :
    let q := 2^r+2
    let n := q^D
    (∀ s t : ℕ, s.Prime → q ≠ s^t) ∧ Nat.clog q n = D ∧
    ∃ d, 1 ≤ d ∧ d ≤ D ∧ ∃ T : Tensor (r+1), Meets 2 r q n D d T := by
  intro q n
  have he : Nat.clog q n = D := Nat.clog_pow _ _ (by unfold q; have := Nat.zero_le (2^r); omega)
  obtain ⟨hn,hc⟩ := binary_band hr (by decide : 1 ≤ 1)
    (by rw [mul_one]; exact width hr) (q:=q) rfl he.symm hd
  exact ⟨hn,he,hc⟩

end PolynomialVFT.Drop
