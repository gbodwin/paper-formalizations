import OnlineReachabilityPreservers.ForkScale

/-! Charge terminal deletions at the fourth-power scale, allowing up to
twice the original vertex budget before the final trim. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice

theorem charge {n p M N B h : ℕ} (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n ≤ M) (long : 100*p ≤ M) (room : N ≤ 2*n)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ M^4)
    (counted : B * (M/(100*p)) * (M/(100*n)) * (M/(100*p)) ≤ 2*(4*h)^4*(N*N)) :
    100*B ≤ M := by
  let D := M/(100*n)
  let L := M/(100*p)
  have d : M ≤ 2*(100*n)*D := Fork.twice (by omega) dense
  have l : M ≤ 2*(100*p)*L := Fork.twice (by omega) long
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^3 by positivity)
  calc
    _ ≤ 100*B*((2*(100*n)*D)*(2*(100*p)*L)^2) := by
      rw [show M^3 = M*M^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul d (Nat.pow_le_pow_left l 2))
    _ = 100*200^3*n*p^2*(B*L*D*L) := by ring
    _ ≤ 100*200^3*n*p^2*(2*(4*h)^4*(2*n*(2*n))) :=
      Nat.mul_le_mul_left _ (counted.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul room room)))
    _ = 800 * (4*h)^4 * 200^3 * n^3 * p^2 := by ring
    _ ≤ M^4 := volume
    _ = _ := by ring

end OnlineReachabilityPreservers.Detour.Splice
