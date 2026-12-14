import OnlineReachabilityPreservers.FallingPeak

/-! A step without a simultaneous success costs 47 bits of the
48th power. The endpoint estimate follows from half-three exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
variable {k q b a X Y : ℕ}

theorem rise (h : 144*X ≤ 73*Y) : 2^47*X^48 ≤ Y^48 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (73:ℕ)^48)
  rw [← mul_assoc,← mul_pow]
  exact (Nat.mul_le_mul_right _ (by decide : (73:ℕ)^48 * 2^47 ≤ 144^48)).trans
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left h 48)

theorem finish (lo : 6 ≤ k) (hq : 0 < q) (cap : q ≤ 2^b)
    (top : b ≤ 2*a) (bot : a ≤ 2*b+1) :
    (peak k (2^a) q)^48 ≤ 2^(256+32*(a+b)) := by
  obtain ⟨rows,nd,ok,eq,_⟩ := attain k (show 0 < 2^a by positivity) hq
  obtain ⟨big,ss,free,mass,bound,_⟩ :=
    attain k (show 0 < 2^a by positivity) (show 0 < 2^b by positivity)
  have le := scaled_rectangle_mass_bound (by decide : 0 < 1) (by decide : 0 < 1)
    bound (by simp) (by simpa using cap) rows nd ok
  rw [eq,one_mul,one_mul,← mass] at le
  have high := Strip.begin_bound lo (Nat.pow_le_pow_right (by decide) (Nat.le_succ a))
    top bot big ss free
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,show (256+32*(a+b))*2 = 512+64*(a+b) by omega]
  exact (Nat.pow_le_pow_left le 96).trans high

end OnlineReachabilityPreservers.Falling
