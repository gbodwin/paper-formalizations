import OnlineReachabilityPreservers.PeakSplit

/-! Convert the simultaneous span bound to a fixed proportion by
taking the width to be ten times the input mean, rounded down. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem estimate {M W A U : ℕ}
    (hp : 0 < p) (dense : 256*n ≤ M) (long : 256*p ≤ M)
    (volume : n^3*p^2 ≤ M^4) (miss : U ≤ n^2)
    (width : W = 10*M/p)
    (loss : W*(M - 2*A) ≤ 2*(2*n*W + M + Nat.sqrt (2*n*U))) :
    M ≤ 3*A := by
  have scale : 99*M ≤ 10*(p*W) := by
    rw [width]
    have := Nat.mod_add_div (10*M) p
    have := Nat.mod_lt (10*M) hp
    omega
  have high : 256 ≤ W := by
    rw [width]
    exact (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have low : 2*(Nat.sqrt (2*n*U)*p) ≤ 3*M^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 4*(Nat.sqrt (2*n*U)^2*p^2) := by rw [mul_pow,mul_pow];rfl
      _ ≤ 4*(2*n*U*p^2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by rw [sq];exact Nat.sqrt_le _))
      _ ≤ 4*(2*n*n^2*p^2) := by gcongr
      _ = 8*(n^3*p^2) := by ring
      _ ≤ 8*M^4 := Nat.mul_le_mul_left 8 volume
      _ ≤ (3*M^2)^2 := by nlinarith [Nat.zero_le (M^4)]
  have q : 198*Nat.sqrt (2*n*U) ≤ 30*(M*W) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = 99*(2*(Nat.sqrt (2*n*U)*p)) := by ring
      _ ≤ 99*(3*M^2) := Nat.mul_le_mul_left _ low
      _ = 3*M*(99*M) := by ring
      _ ≤ 3*M*(10*(p*W)) := Nat.mul_le_mul_left _ scale
      _ = _ := by ring
  have h := Nat.mul_le_mul_right W dense
  have k := Nat.mul_le_mul_right M high
  rw [mul_assoc 256 n] at h
  rw [mul_comm W M] at k
  rw [mul_comm W,mul_assoc 2 n] at loss
  have mid : 3*((M - 2*A)*W) ≤ M*W := by omega
  have tail : 3*(M - 2*A) ≤ M := Nat.le_of_mul_le_mul_right
    (by rw [mul_assoc];exact mid) (by omega : 0 < W)
  omega

end OnlineReachabilityPreservers.PeakCount
