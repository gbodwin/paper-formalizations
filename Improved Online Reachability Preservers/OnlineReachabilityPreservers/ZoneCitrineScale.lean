import OnlineReachabilityPreservers.ZoneCitrineCore

/-! Absolute constants in the fifth-power test. Both factors are measured at the original averages. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {M A : ℕ}

theorem scale (hn : 0 < n) (tall : 16384*n ≤ M) :
    M ≤ 32768*n*(M/(16384*n)) ∧ 4096*(n*(M/(16384*n)+3)) ≤ M := by
  let d := M/(16384*n)
  have low : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega : 0 < 16384*n)).mpr (by simpa)
  have le := Nat.mul_div_le M (16384*n)
  have lt := Nat.lt_mul_div_succ M (by omega : 0 < 16384*n)
  have mon := Nat.mul_le_mul_left n low
  dsimp [d] at mon
  rw [mul_add,mul_one, mul_assoc] at lt
  rw [mul_assoc] at le
  rw [mul_assoc, mul_add n]
  omega

theorem charge (hn : 0 < n) (hp : 0 < p) (tall : 16384*n ≤ M) (long : 128*p ≤ M)
    (volume : 2^53 * n^3 * p^3 ≤ M^5)
    (counted : A * (M/(128*p)) * (M/(16384*n)) * (M/(128*p)) * (M/(16384*n)) ≤ n*p) :
    128*A ≤ M := by
  let d := M/(16384*n)
  let r := M/(128*p)
  have large : M ≤ 32768*n*d := (scale hn tall).1
  have wide : M ≤ 256*p*r := by
    have low : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 128*p)).mpr (by simpa)
    have lt := Nat.lt_mul_div_succ M (by omega : 0 < 128*p)
    have mon := Nat.mul_le_mul_left p low
    change M < 128*p*(r+1) at lt
    rw [mul_add,mul_one,mul_assoc] at lt
    rw [mul_assoc]
    omega
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^4 by positivity)
  calc
    _ ≤ 128*A*((256*p*r)^2*(32768*n*d)^2) := by
      rw [show M^4 = M^2*M^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left wide 2) (Nat.pow_le_pow_left large 2))
    _ = 2^53*n^2*p^2*(A*r*d*r*d) := by ring
    _ ≤ 2^53*n^2*p^2*(n*p) := Nat.mul_le_mul_left _ counted
    _ = 2^53*n^3*p^3 := by ring
    _ ≤ M^5 := volume
    _ = M*M^4 := by ring

end OnlineReachabilityPreservers.Detour.Citrine
