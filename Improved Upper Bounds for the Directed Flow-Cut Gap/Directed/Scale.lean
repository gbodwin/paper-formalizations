import Directed.Nine
namespace Directed.Witness
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m N : ℕ}

theorem exponential (hm : 1 ≤ m) :
    factor m (m^2) ((2:K)^(4*m)) ≤ 2^(45*m) := by
  let q := (2:K)^m
  have hq : 2 ≤ q := le_self_pow₀ (by norm_num) (by omega)
  have ho : 1 ≤ q := by linarith
  have hq' := zero_lt_one.trans_le ho
  have hm' : (m:K) ≤ q := by unfold q; exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h1 : (m:K)^2+1 ≤ q^3 := calc
    _ ≤ q^2+q^2 := add_le_add (by gcongr) (one_le_pow₀ ho)
    _ = q^2*2 := by ring
    _ ≤ q^2*q := by gcongr
    _ = _ := by ring
  have h2 : (4:K)^m = q^2 := by
    rw [show (4:K)=2^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
  have h3 : (2:K)^(4*m) = q^4 := by rw [Nat.mul_comm,pow_mul]
  have h4 : loss m (m^2) ((2:K)^(4*m)) ≤ q^23 := by
    unfold loss
    rw [Nat.cast_pow,h2,h3]
    have hc : (768:K) ≤ q^10 :=
      (by norm_num : (768:K) ≤ 2^10).trans (by gcongr)
    calc
      _ ≤ q^10*q*(q^3)^2*q^2*q^4 := by gcongr
      _ = _ := by ring
  have h5 : 1 + loss m (m^2) ((2:K)^(4*m)) ≤ q^24 := calc
    _ ≤ q^23+q^23 := add_le_add (one_le_pow₀ ho) h4
    _ = q^23*2 := by ring
    _ ≤ q^23*q := by gcongr
    _ = _ := by ring
  have h6 : 32*(4:K)^m ≤ q^7 := by
    rw [h2]
    have e : (32:K) ≤ q^5 := (by norm_num : (32:K) ≤ 2^5).trans (by gcongr)
    exact (mul_le_mul_of_nonneg_right e (sq_nonneg q)).trans_eq (by ring)
  unfold factor
  calc
    _ ≤ q^24*(q^7)^3 := by gcongr
    _ = q^45 := by ring
    _ = _ := by rw [Nat.mul_comm,pow_mul]

theorem envelope [FloorSemiring K] (hm : 1 ≤ m) (hn : N ≤ 2^(m^2)) :
    Nine N ((2:K)^(45*m)) := by
  have e : (N:K)^3 < ((2:K)^(4*m))^m := calc
    _ ≤ ((2:K)^(m^2))^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
    _ < _ := by
      rw [← pow_mul,← pow_mul]
      apply pow_lt_pow_right₀ (by norm_num)
      nlinarith
  intro V i G L hn' hl hl'
  obtain ⟨Y,hy,hc⟩ := nine hn (by positivity) e V G L hn' hl hl'
  have hf := factor_one m (m^2) (show 0 < (2:K)^(4*m) by positivity)
  have h := zero_le_one.trans hf
  have hL := zero_lt_one.trans_le hl
  exact ⟨Y,hy,hc.trans (by gcongr; exact exponential hm)⟩
end Directed.Witness
