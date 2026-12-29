import Unlayered.InnerGrid
import Mathlib.Data.Nat.Factorial.Basic

namespace Unlayered.InnerGrid
open Inner Grid

/-- Exact aspect ratio and simultaneous congruences can be imposed at
any sufficiently large scale by taking an even c. -/
theorem widths {c : ℕ} (hc : 2 ≤ c) (he : 2 ∣ c) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ w h : ℕ,
      n ≤ h ∧ h ≤ 2*n ∧ 2 ∣ h ∧ 4*w = h*c^100 ∧ 4*c^102 ≤ w ∧
      Conditions w h (c^102 : ℕ) (W c) ∧
      ∀ v ∈ W c, v.1 ∣ (w : ℤ) - (c : ℤ)^102/2 := by
  let L := (c^102).factorial
  have hp : 0 < L := Nat.factorial_pos _
  have hc₂ : 2 ∣ c^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left he _
  refine ⟨4*L + 20*c^2,?_⟩
  intro n hn
  let k := n/(4*L)+1
  let a := c^2/2 + L*k
  have h₁ : n < 4*L*k := by
    unfold k
    rw [mul_add,mul_one]
    have hlt := Nat.mod_lt n (by omega : 0 < 4*L)
    have hm := Nat.mod_add_div n (4*L)
    omega
  have h₂ : 4*L*k ≤ n + 4*L := by
    unfold k
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le n (4*L)) _
  have hl : n ≤ 4*a := by unfold a; rw [mul_add,← mul_assoc]; omega
  have hu : 4*a ≤ 2*n := by unfold a; rw [mul_add,← mul_assoc]; omega
  have hw : 4*c^102 ≤ c^100*a := by
    rw [show c^102 = c^100*c^2 by ring, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have ha : 4*(c^100*a) = 4*a*c^100 := by ring
  refine ⟨c^100*a,4*a,hl,hu,by omega,ha,hw,cond hc hw ha.le,?_⟩
  intro v hv
  have hr : 2*(c : ℤ) ≤ (c : ℤ)^102 := by
    linarith [radius (show 2 ≤ (c : ℤ) by omega),sq_nonneg (c : ℤ)]
  have hv' : v ∈ (W c : Set Vec) := hv
  rw [exact_set] at hv'
  obtain ⟨j,hj,hj'⟩ := hv'
  have hb : (c : ℤ)^102 ≤ 2*v.1 ∧ v.1 ≤ (c : ℤ)^102 := by
    rw [hj']
    exact X_bounds hj hr
  have hc' : 0 < (c : ℤ)^102 := by positivity
  have hd : v.1.toNat ∣ L := Nat.dvd_factorial (by omega)
    (by have : v.1 ≤ ((c^102 : ℕ) : ℤ) := by simpa using hb.2
        omega)
  have hdiv : v.1 ∣ (L : ℤ) := by
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ v.1)] using Int.natCast_dvd_natCast.mpr hd
  have hh : c^100*a = c^102/2 + c^100*(L*k) := by
    unfold a
    rw [mul_add,← Nat.mul_div_assoc _ hc₂,← pow_add]
  rw [hh,Nat.cast_add,Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat,add_comm,add_sub_cancel_right,
    Nat.cast_mul,Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv _) _

/-- Use the first integer strictly above the subdivision ratio. This changes the number of
vertices by at most a factor two when there are at least as many vertices as pairs. -/
theorem subdivision {n p : ℕ} (hp : 0 < p) (hn : p ≤ n) :
    ∃ z : ℕ, 0 < z ∧ n ≤ p*z ∧ p*(z-1) ≤ n ∧ p*z ≤ 2*n := by
  refine ⟨n/p+1,Nat.succ_pos _,?_⟩
  have := Nat.mod_lt n hp
  have := Nat.mod_add_div n p
  rw [Nat.add_sub_cancel,mul_add,mul_one]
  omega
end Unlayered.InnerGrid
